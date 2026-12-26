module

public import StackMHS.Boundary.Branches
public import StackMHS.Weights.Purity

/-!
# A signed row of mixed Hodge structures

For a covariant diagram on finite sets and injections, take the alternating
part in every degree. The normalized signed average is a projector in mixed
Hodge structures, so its range is a genuine rational substructure. The
alternating face differential restricts to these substructures and squares
to zero. This applies to the cohomology of ordered branch spaces in any
fixed degree, including diagrams with non-free symmetric group actions.
-/

@[expose] public noncomputable section

open CategoryTheory Equiv

universe u

namespace StackMHS.Boundary

open Branches

/-- A covariant diagram of mixed Hodge structures on finite sets and injections,
including the empty set. -/
structure BranchRow where
  obj : ℕ → MHSCat.{u}
  map {m n : ℕ} : (Fin m ↪ Fin n) → MHS.Hom (obj m).str (obj n).str
  map_refl {n : ℕ} (x : obj n) : map (Function.Embedding.refl _) x = x
  map_trans {l m n : ℕ} (f : Fin l ↪ Fin m) (g : Fin m ↪ Fin n) (x : obj l) :
    map g (map f x) = map (f.trans g) x

namespace BranchRow

variable (R : BranchRow.{u}) {n : ℕ}

/-- Pullback through the left relabelling action on ordered branches. -/
def relabel (σ : Perm (Fin n)) := R.map σ.symm.toEmbedding

@[simp] theorem relabel_one (x : R.obj n) :
    R.relabel (1 : Perm (Fin n)) x = x := R.map_refl x

theorem relabel_comp (σ τ : Perm (Fin n)) (x : R.obj n) :
    R.relabel σ (R.relabel τ x) = R.relabel (τ * σ) x :=
  R.map_trans τ.symm.toEmbedding σ.symm.toEmbedding x

private theorem sign_sq (σ : Perm (Fin n)) : permSign σ * permSign σ = 1 := by
  have hi : permSign σ⁻¹ = permSign σ := by simp [permSign]
  calc
    _ = permSign σ⁻¹ * permSign σ := by rw [hi]
    _ = 1 := by rw [← permSign_mul, inv_mul_cancel, permSign_one]

/-- The sign subspace, specified by the action of all permutations. -/
def alternating (n : ℕ) : Submodule ℚ (R.obj n) where
  carrier := {a | ∀ σ : Perm (Fin n), R.relabel σ a = permSign σ • a}
  zero_mem' := by intro σ; simp
  add_mem' := by
    intro a b ha hb σ
    rw [map_add, ha σ, hb σ, smul_add]
  smul_mem' := by
    intro c a ha σ
    rw [map_smul, ha σ, smul_comm c]

theorem mem_alternating {x : R.obj n} :
    x ∈ R.alternating n ↔ ∀ σ : Perm (Fin n), R.relabel σ x = permSign σ • x := Iff.rfl

/-- The degree-zero and degree-one terms are unaltered. -/
theorem alternating_eq_top (hn : n ≤ 1) : R.alternating n = ⊤ := by
  apply top_unique
  intro x _ σ
  rw [perm_eq_one_of_le_one σ hn, relabel_one, permSign_one, one_smul]

/-- Normalized signed average over all n! permutations. -/
def projector (n : ℕ) : MHS.Hom (R.obj n).str (R.obj n).str :=
  (Fintype.card (Perm (Fin n)) : ℚ)⁻¹ • ∑ σ : Perm (Fin n), permSign σ • R.relabel σ

theorem projector_apply (x : R.obj n) :
    R.projector n x = (Fintype.card (Perm (Fin n)) : ℚ)⁻¹ •
      ∑ σ : Perm (Fin n), permSign σ • R.relabel σ x := by
  change MHS.Hom.toLinearMapₗ
    ((Fintype.card (Perm (Fin n)) : ℚ)⁻¹ • ∑ σ : Perm (Fin n), permSign σ • R.relabel σ) x = _
  rw [map_smul, LinearMap.smul_apply, map_sum, LinearMap.sum_apply]
  simp only [map_smul, LinearMap.smul_apply]
  rfl

theorem projector_mem (x : R.obj n) : R.projector n x ∈ R.alternating n := by
  intro σ
  rw [projector_apply, map_smul, smul_comm (permSign σ), map_sum]
  congr 1
  rw [Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight σ) _ _ fun τ => ?_
  change R.relabel σ (permSign τ • R.relabel τ x) =
    permSign σ • permSign (τ * σ) • R.relabel (τ * σ) x
  rw [map_smul, relabel_comp, smul_smul, permSign_mul, mul_left_comm, sign_sq, mul_one]

theorem projector_fixed {x : R.obj n} (hx : x ∈ R.alternating n) :
    R.projector n x = x := by
  rw [projector_apply]
  have hs (σ : Perm (Fin n)) : permSign σ • R.relabel σ x = x := by
    rw [hx σ, smul_smul, sign_sq, one_smul]
  simp only [hs, Finset.sum_const, Finset.card_univ]
  have h : (Fintype.card (Perm (Fin n)) : ℚ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  rw [← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ h]

@[simp] theorem projector_idempotent (n : ℕ) :
    (R.projector n).comp (R.projector n) = R.projector n :=
  MHS.Hom.ext (LinearMap.ext fun x => R.projector_fixed (R.projector_mem x))

theorem projector_range (n : ℕ) :
    LinearMap.range (R.projector n).toLinearMap = R.alternating n := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    exact R.projector_mem x
  · intro x hx
    exact ⟨x, R.projector_fixed hx⟩

/-- The alternating part is a mixed Hodge substructure. -/
theorem isSub (n : ℕ) : (R.obj n).str.IsSub (R.alternating n) := by
  rw [← R.projector_range n]
  exact (R.projector n).isSub_range

/-- The n-branch term with its induced filtrations. -/
abbrev term (n : ℕ) := MHSCat.of (R.isSub n).sub

/-- Purity in a fixed cohomological degree passes to the alternating part. -/
theorem term_pure {q : ℤ} (h : (R.obj n).str.IsPure q) : (R.term n).str.IsPure q :=
  h.sub (R.isSub n)

/-- Inclusion of the sign subspace. -/
abbrev inclusion (n : ℕ) := (R.isSub n).inclusion

/-- The projector with its range restricted to the sign subspace. -/
def projection (n : ℕ) : MHS.Hom (R.obj n).str (R.term n).str :=
  (R.projector n).liftSub (R.isSub n) (R.projector_range n).le

@[simp] theorem projection_inclusion (n : ℕ) :
    (R.projection n).comp (R.inclusion n) = MHS.Hom.id (R.term n).str :=
  MHS.Hom.ext (LinearMap.ext fun x => Subtype.ext (R.projector_fixed x.property))

@[simp] theorem inclusion_projection (n : ℕ) :
    (R.inclusion n).comp (R.projection n) = R.projector n :=
  MHS.Hom.inclusion_liftSub ..

/-- Signed sum of all cofaces on the full object. -/
def faceSum (n : ℕ) : MHS.Hom (R.obj n).str (R.obj (n + 1)).str :=
  ∑ i : Fin (n + 1), faceSign i • R.map i.succAboveEmb

theorem faceSum_apply (x : R.obj n) :
    R.faceSum n x = ∑ i : Fin (n + 1), faceSign i • R.map i.succAboveEmb x := by
  change MHS.Hom.toLinearMapₗ
    (∑ i : Fin (n + 1), faceSign i • R.map i.succAboveEmb) x = _
  rw [map_sum, LinearMap.sum_apply]
  simp only [map_smul, LinearMap.smul_apply]
  rfl

/-- Removing one branch before relabelling is equivalent to relabelling the
remaining branches and then including them. -/
theorem relabel_coface (σ : Perm (Fin (n + 1))) (i : Fin (n + 1)) :
    ∃ τ : Perm (Fin n),
      (∀ x, R.relabel σ (R.map (σ i).succAboveEmb x) =
        R.map i.succAboveEmb (R.relabel τ x)) ∧
      faceSign (σ i) * permSign τ = permSign σ * faceSign i := by
  obtain ⟨τ, hτ, hs⟩ := perm_delete σ i
  refine ⟨τ, fun x => ?_, hs⟩
  rw [relabel, relabel, map_trans, map_trans]
  have h : (σ i).succAboveEmb.trans σ.symm.toEmbedding =
      τ.symm.toEmbedding.trans i.succAboveEmb := by
    apply Function.Embedding.ext
    intro j
    change σ.symm ((σ i).succAbove j) = i.succAbove (τ.symm j)
    apply σ.injective
    rw [σ.apply_symm_apply, hτ, τ.apply_symm_apply]
  rw [h]

theorem faceSum_mem {x : R.obj n} (hx : x ∈ R.alternating n) :
    R.faceSum n x ∈ R.alternating (n + 1) := by
  intro σ
  rw [faceSum_apply, map_sum, Finset.smul_sum]
  symm
  refine Fintype.sum_equiv σ _ _ fun i => ?_
  obtain ⟨τ, hτ, hs⟩ := R.relabel_coface σ i
  rw [map_smul, hτ, hx τ, map_smul, smul_smul, smul_smul, hs]

theorem faceSum_sq (n : ℕ) :
    (R.faceSum (n + 1)).comp (R.faceSum n) = 0 := by
  apply MHS.Hom.ext
  apply LinearMap.ext
  intro x
  change R.faceSum (n + 1) (R.faceSum n x) = 0
  rw [faceSum_apply, faceSum_apply]
  simp only [map_sum, map_smul, Finset.smul_sum, smul_smul, map_trans]
  rw [← Fintype.sum_prod_type']
  refine Finset.sum_ninvolution
    (fun p : Fin (n + 2) × Fin (n + 1) => (p.1.succAbove p.2, p.2.predAbove p.1))
    ?_ ?_ (fun _ => Finset.mem_univ _) ?_
  · rintro ⟨i, j⟩
    have h : (j.predAbove i).succAboveEmb.trans (i.succAbove j).succAboveEmb =
        j.succAboveEmb.trans i.succAboveEmb :=
      Function.Embedding.ext (Fin.succAbove_succAbove_succAbove_predAbove i j)
    simp only [faceSign_exchange, h, neg_smul, add_neg_cancel]
  · rintro ⟨i, j⟩ _ h
    exact i.succAbove_ne j (congrArg Prod.fst h)
  · rintro ⟨i, j⟩
    exact Prod.ext (Fin.succAbove_succAbove_predAbove i j) (Fin.predAbove_predAbove_succAbove i j)

/-- Restrict the signed differential to the sign subspace in mixed Hodge structures. -/
def differential (n : ℕ) : MHS.Hom (R.term n).str (R.term (n + 1)).str :=
  ((R.faceSum n).comp (R.inclusion n)).liftSub (R.isSub (n + 1)) (by
    rintro _ ⟨x, rfl⟩
    exact R.faceSum_mem x.property)

@[simp] theorem inclusion_differential (n : ℕ) :
    (R.inclusion (n + 1)).comp (R.differential n) = (R.faceSum n).comp (R.inclusion n) :=
  MHS.Hom.inclusion_liftSub ..

theorem differential_apply (x : R.alternating n) :
    (R.differential n x).val =
      ∑ i : Fin (n + 1), faceSign i • R.map i.succAboveEmb x.val :=
  R.faceSum_apply x.val

theorem differential_sq (n : ℕ) :
    (R.differential (n + 1)).comp (R.differential n) = 0 := by
  apply MHS.Hom.ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  exact DFunLike.congr_fun (R.faceSum_sq n) x.val

/-- The alternating cochain complex of a row, with its actual mixed Hodge structures. -/
abbrev cochains : CochainComplex MHSCat.{u} ℕ :=
  CochainComplex.of R.term (fun n => MHSCat.ofHom (R.differential n))
    (fun n => MHSCat.hom_ext (congrArg MHS.Hom.toLinearMap (R.differential_sq n)))

@[simp] theorem cochains_d (n : ℕ) :
    R.cochains.d n (n + 1) = MHSCat.ofHom (R.differential n) :=
  CochainComplex.of_d R.term (fun i => MHSCat.ofHom (R.differential i)) n

/-- Homology of this row remains pure in the same weight as the ambient
cohomology at the corresponding term. -/
theorem homology_pure {q : ℤ} (h : (R.obj n).str.IsPure q) :
    (R.cochains.homology n).str.IsPure q :=
  MHSCat.isPure_homology R.cochains n (R.term_pure h)

/-- A map of branch rows preserves the entire injection diagram. -/
@[ext]
structure Hom (R S : BranchRow.{u}) where
  app (n : ℕ) : MHS.Hom (R.obj n).str (S.obj n).str
  naturality {m n : ℕ} (i : Fin m ↪ Fin n) (x : R.obj m) :
    app n (R.map i x) = S.map i (app m x)

namespace Hom

variable {R S T : BranchRow.{u}} (f : Hom R S)

def id (R : BranchRow.{u}) : Hom R R where
  app n := MHS.Hom.id (R.obj n).str
  naturality _ _ := rfl

def comp (g : Hom S T) (f : Hom R S) : Hom R T where
  app n := (g.app n).comp (f.app n)
  naturality i x := by
    change g.app _ (f.app _ (R.map i x)) = T.map i (g.app _ (f.app _ x))
    rw [f.naturality, g.naturality]

theorem relabel_comm (σ : Perm (Fin n)) (x : R.obj n) :
    f.app n (R.relabel σ x) = S.relabel σ (f.app n x) :=
  f.naturality σ.symm.toEmbedding x

theorem projector_comm (x : R.obj n) :
    f.app n (R.projector n x) = S.projector n (f.app n x) := by
  simp only [projector_apply, map_smul, map_sum, relabel_comm]

theorem map_mem {x : R.obj n} (hx : x ∈ R.alternating n) :
    f.app n x ∈ S.alternating n := by
  intro σ
  rw [← f.relabel_comm, hx σ, map_smul]

/-- The induced Hodge morphism on alternating subspaces. -/
def termMap (n : ℕ) : MHS.Hom (R.term n).str (S.term n).str :=
  ((f.app n).comp (R.inclusion n)).liftSub (S.isSub n) (by
    rintro _ ⟨x, rfl⟩
    exact f.map_mem x.property)

@[simp] theorem termMap_apply (x : R.alternating n) :
    (f.termMap n x).val = f.app n x.val := rfl

theorem faceSum_comm (x : R.obj n) :
    f.app (n + 1) (R.faceSum n x) = S.faceSum n (f.app n x) := by
  simp only [faceSum_apply, map_sum, map_smul, f.naturality]

theorem differential_comm (n : ℕ) :
    (S.differential n).comp (f.termMap n) =
      (f.termMap (n + 1)).comp (R.differential n) :=
  MHS.Hom.ext (LinearMap.ext fun x => Subtype.ext (f.faceSum_comm x.val).symm)

/-- The resulting map of signed complexes in mixed Hodge structures. -/
def cochainsMap : R.cochains ⟶ S.cochains :=
  CochainComplex.ofHom (fun n => MHSCat.ofHom (f.termMap n)) (by
    intro n
    rw [cochains_d, cochains_d]
    exact MHSCat.hom_ext (congrArg MHS.Hom.toLinearMap (f.differential_comm n)))

@[simp] theorem cochainsMap_id (R : BranchRow.{u}) :
    (id R).cochainsMap = 𝟙 R.cochains := by
  apply HomologicalComplex.hom_ext
  intro n
  rfl

@[simp] theorem cochainsMap_comp (g : Hom S T) :
    (g.comp f).cochainsMap = f.cochainsMap ≫ g.cochainsMap := by
  apply HomologicalComplex.hom_ext
  intro n
  rfl

end Hom

end BranchRow

end StackMHS.Boundary
