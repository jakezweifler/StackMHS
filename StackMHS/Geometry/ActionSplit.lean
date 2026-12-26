module

public import StackMHS.Geometry.ActionNerve
public import Mathlib.AlgebraicTopology.ExtraDegeneracy

/-!
# A split resolution of the scheme carrying a finite action

On the homogeneous simplicial scheme projecting to X, prepend the
identity to get a contraction. The augmentation commutes with the
action, though the chosen contraction need not.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

namespace StackMHS.ActionNerve

variable {S : Scheme.{0}} (G : Type) [Group G] [Finite G] (X : SFT S)

def forgetLabels (n : SimplexCategory) : copies X (Labels G n) ⟶ X :=
  Sigma.desc (fun _ => 𝟙 X)

omit [Group G] in
@[reassoc] theorem include_forgetLabels {n : SimplexCategory} (v : Labels G n) :
    includeCopy X v ≫ forgetLabels G X n = 𝟙 X := Sigma.ι_comp_desc _ _

def augmented : SimplicialObject.Augmented (SFT S) where
  left := homogeneous G X
  right := X
  hom :=
    { app := fun n => forgetLabels G X n.unop
      naturality := by
        intro i j f
        change homogeneousMap X G f.unop ≫ forgetLabels G X j.unop =
          forgetLabels G X i.unop ≫ 𝟙 X
        apply Sigma.hom_ext
        intro v
        rw [Category.comp_id, include_homogeneous_assoc, include_forgetLabels,
          include_forgetLabels] }

variable {G X}

def augmentedDeck (a : G →* End X) (h : G) : augmented G X ⟶ augmented G X where
  left := deck a h
  right := (a h).asHom
  w := by
    ext1 n
    change deckLevel a h n.unop ≫ forgetLabels G X n.unop =
      forgetLabels G X n.unop ≫ (a h).asHom
    apply Sigma.hom_ext
    intro v
    rw [include_deckLevel_assoc, include_forgetLabels, include_forgetLabels_assoc,
      Category.comp_id]

def prepend {n : ℕ} (v : Labels G ⦋n⦌) : Labels G ⦋n+1⦌ := Fin.cons 1 v

omit [Finite G] in
theorem prepend_face (n : ℕ) (i : Fin (n + 2)) (v : Labels G ⦋n+1⦌) :
    reindex (SimplexCategory.δ i.succ) (prepend v) =
      prepend (reindex (SimplexCategory.δ i) v) := by
  funext k
  change Fin.cons (α := fun _ => G) (1 : G) v (i.succ.succAbove k) =
    Fin.cons (α := fun _ => G) 1 (fun j => v (i.succAbove j)) k
  cases k using Fin.cases with
  | zero => simp
  | succ j => simp only [Fin.succ_succAbove_succ, Fin.cons_succ]

omit [Finite G] in
theorem prepend_degeneracy (n : ℕ) (i : Fin (n + 1)) (v : Labels G ⦋n⦌) :
    reindex (SimplexCategory.σ i.succ) (prepend v) =
      prepend (reindex (SimplexCategory.σ i) v) := by
  funext k
  change Fin.cons (α := fun _ => G) (1 : G) v (i.succ.predAbove k) =
    Fin.cons (α := fun _ => G) 1 (fun j => v (i.predAbove j)) k
  cases k using Fin.cases with
  | zero => simp
  | succ j => simp only [Fin.succ_predAbove_succ, Fin.cons_succ]

variable (G X)

def insert (n : ℕ) : copies X (Labels G ⦋n⦌) ⟶ copies X (Labels G ⦋n+1⦌) :=
  Sigma.desc fun v => includeCopy X (prepend v)

@[reassoc] theorem include_insert {n : ℕ} (v : Labels G ⦋n⦌) :
    includeCopy X v ≫ insert G X n = includeCopy X (prepend v) :=
  Sigma.ι_comp_desc _ _

/-- The contraction induced by the unit of G. -/
def extra : SimplicialObject.Augmented.ExtraDegeneracy (augmented G X) where
  s' := includeCopy X (fun _ : Fin 1 => (1 : G))
  s := insert G X
  s'_comp_ε := include_forgetLabels G X (n := ⦋0⦌) _
  s₀_comp_δ₁ := by
    change insert G X 0 ≫ homogeneousMap X G (SimplexCategory.δ 1) =
      forgetLabels G X ⦋0⦌ ≫ _
    apply Sigma.hom_ext
    intro v
    rw [include_insert_assoc, include_homogeneous, include_forgetLabels_assoc]
    congr 1
    funext j
    fin_cases j
    rfl
  s_comp_δ₀ n := by
    change insert G X n ≫ homogeneousMap X G (SimplexCategory.δ 0) = 𝟙 _
    apply Sigma.hom_ext
    intro v
    rw [include_insert_assoc, include_homogeneous, Category.comp_id]
    congr 1
  s_comp_δ n i := by
    change insert G X (n+1) ≫ homogeneousMap X G (SimplexCategory.δ i.succ) =
      homogeneousMap X G (SimplexCategory.δ i) ≫ insert G X n
    apply Sigma.hom_ext
    intro v
    rw [include_insert_assoc, include_homogeneous_assoc, include_insert,
      include_homogeneous, prepend_face]
  s_comp_σ n i := by
    change insert G X n ≫ homogeneousMap X G (SimplexCategory.σ i.succ) =
      homogeneousMap X G (SimplexCategory.σ i) ≫ insert G X (n+1)
    apply Sigma.hom_ext
    intro v
    rw [include_insert_assoc, include_homogeneous_assoc, include_insert,
      include_homogeneous, prepend_degeneracy]

end StackMHS.ActionNerve
