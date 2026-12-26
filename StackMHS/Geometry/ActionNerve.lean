module

public import StackMHS.Geometry.QuasiProjectiveCoproduct
public import Mathlib.AlgebraicTopology.SimplicialObject.Basic

/-!
# The simplicial scheme of a finite group action

For a left action of G on X use homogeneous coordinates
(g₀, …, gₙ, x) modulo simultaneous change of basepoint
(gᵢ, x) ↦ (gᵢ h⁻¹, h x). Normalize by setting g₀ = 1. A simplex is a
string of vertices gᵢ x and arrows gⱼ gᵢ⁻¹. Thus degree n is the finite
disjoint union of copies of X indexed by n independent elements of G.
The projection from the homogeneous construction has a section in each
degree, with the action transitive on each fiber of labels.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

namespace StackMHS.ActionNerve

variable {G : Type} [Group G] {m n l : SimplexCategory}

/-- Homogeneous coordinates of a simplex. -/
abbrev Labels (G : Type) (n : SimplexCategory) := Fin (n.len + 1) → G

abbrev Normalized (G : Type) [Group G] (n : SimplexCategory) :=
  {v : Labels G n // v 0 = 1}

def reindex (f : m ⟶ n) (v : Labels G n) : Labels G m := v ∘ f.toOrderHom

def normalize (v : Labels G n) : Normalized G n :=
  ⟨fun k => v k * (v 0)⁻¹, mul_inv_cancel _⟩

theorem normalize_id (v : Normalized G n) : normalize v.val = v := by
  ext i
  simp [normalize, v.property]

theorem normalize_reindex (f : m ⟶ n) (v : Labels G n) :
    normalize (reindex f (normalize v).val) = normalize (reindex f v) := by
  ext i
  simp [normalize, reindex, mul_assoc]

omit [Group G] in
theorem reindex_comp (f : l ⟶ m) (g : m ⟶ n) (v : Labels G n) :
    reindex f (reindex g v) = reindex (f ≫ g) v := rfl

def translate (h : G) (v : Labels G n) : Labels G n := fun k => v k * h⁻¹

theorem normalize_translate (h : G) (v : Labels G n) :
    normalize (translate h v) = normalize v := by
  ext i
  simp [normalize, translate, mul_assoc]

variable {S : Scheme.{0}} {X : SFT S} [Finite G] (a : G →* End X)

abbrev copies (X : SFT S) (J : Type) [Finite J] := ∐ fun _ : J => X

abbrev includeCopy (X : SFT S) {J : Type} [Finite J] (k : J) :
    X ⟶ copies X J := Sigma.ι (fun _ : J => X) k

def homogeneousMap (X : SFT S) (G : Type) [Finite G] (f : m ⟶ n) :
    copies X (Labels G n) ⟶ copies X (Labels G m) :=
  Sigma.desc (fun v => includeCopy X (reindex f v))

/-- Forgetting coordinates on homogeneous strings leaves the marked point fixed. -/
def homogeneous (G : Type) [Finite G] (X : SFT S) : SimplicialObject (SFT S) where
  obj n := copies X (Labels G n.unop)
  map f := homogeneousMap X G f.unop
  map_id _ := by
    unfold homogeneousMap
    apply Sigma.hom_ext
    intro v
    rw [Sigma.ι_comp_desc, Category.comp_id]
    rfl
  map_comp _ _ := by
    unfold homogeneousMap
    apply Sigma.hom_ext
    intro v
    simp only [includeCopy, Sigma.ι_comp_desc, Sigma.ι_comp_desc_assoc]
    rfl

/-- The map of normal forms, with the change of basepoint on X. -/
def normalMap (f : m ⟶ n) :
    copies X (Normalized G n) ⟶ copies X (Normalized G m) :=
  Sigma.desc fun v => (a (reindex f v.val 0)).asHom ≫
    includeCopy X (normalize (reindex f v.val))

@[reassoc] theorem include_normalMap (f : m ⟶ n) (v : Normalized G n) :
    includeCopy X v ≫ normalMap a f =
      (a (reindex f v.val 0)).asHom ≫ includeCopy X (normalize (reindex f v.val)) :=
  Sigma.ι_comp_desc _ _

theorem normalMap_id (n : SimplexCategory) : normalMap a (𝟙 n) = 𝟙 _ := by
  apply Sigma.hom_ext
  intro v
  rw [include_normalMap, Category.comp_id, show reindex (𝟙 n) v.val = v.val from rfl,
    v.property, normalize_id v, map_one, End.one_asHom, Category.id_comp]

theorem normalMap_comp (f : l ⟶ m) (g : m ⟶ n) :
    normalMap a (f ≫ g) = normalMap a g ≫ normalMap a f := by
  apply Sigma.hom_ext
  intro v
  rw [include_normalMap, include_normalMap_assoc, include_normalMap,
    normalize_reindex, reindex_comp, ← Category.assoc, ← End.mul_asHom, ← map_mul]
  have e : reindex f (normalize (reindex g v.val)).val 0 * reindex g v.val 0 =
      reindex (f ≫ g) v.val 0 := by
    change (reindex (f ≫ g) v.val 0 * (reindex g v.val 0)⁻¹) * reindex g v.val 0 = _
    exact inv_mul_cancel_right _ _
  rw [e]

/-- The action groupoid nerve in normalized coordinates. -/
def nerve : SimplicialObject (SFT S) where
  obj n := copies X (Normalized G n.unop)
  map f := normalMap a f.unop
  map_id n := normalMap_id a n.unop
  map_comp f g := normalMap_comp a g.unop f.unop

omit [Group G] in
@[reassoc] theorem include_homogeneous (f : m ⟶ n) (v : Labels G n) :
    includeCopy X v ≫ homogeneousMap X G f = includeCopy X (reindex f v) :=
  Sigma.ι_comp_desc _ _

def deckLevel (h : G) (n : SimplexCategory) :
    copies X (Labels G n) ⟶ copies X (Labels G n) :=
  Sigma.desc fun v => (a h).asHom ≫ includeCopy X (translate h v)

@[reassoc] theorem include_deckLevel (h : G) (v : Labels G n) :
    includeCopy X v ≫ deckLevel a h n = (a h).asHom ≫ includeCopy X (translate h v) :=
  Sigma.ι_comp_desc _ _

def deck (h : G) : homogeneous G X ⟶ homogeneous G X where
  app n := deckLevel a h n.unop
  naturality i j f := by
    change homogeneousMap X G f.unop ≫ deckLevel a h _ =
      deckLevel a h _ ≫ homogeneousMap X G f.unop
    apply Sigma.hom_ext
    intro v
    rw [include_homogeneous_assoc, include_deckLevel_assoc, include_deckLevel, include_homogeneous]
    rfl

/-- Simultaneous change of homogeneous coordinates and marked point. -/
def deckAction : G →* End (homogeneous G X) where
  toFun h := .of (deck a h)
  map_one' := by
    apply End.ext
    change deck a 1 = 𝟙 _
    ext1 n
    apply Sigma.hom_ext
    intro v
    change includeCopy X v ≫ deckLevel a 1 n.unop = includeCopy X v ≫ 𝟙 _
    rw [include_deckLevel, map_one, End.one_asHom, Category.id_comp, Category.comp_id]
    congr 1
    ext k
    simp [translate]
  map_mul' h k := by
    apply End.ext
    change deck a (h * k) = deck a k ≫ deck a h
    ext1 n
    apply Sigma.hom_ext
    intro v
    change includeCopy X v ≫ deckLevel a (h * k) n.unop =
      includeCopy X v ≫ deckLevel a k n.unop ≫ deckLevel a h n.unop
    rw [include_deckLevel, include_deckLevel_assoc, include_deckLevel, map_mul, End.mul_asHom,
      Category.assoc]
    have e : translate (h * k) v = translate h (translate k v) := by
      ext j
      simp [translate, mul_assoc]
    rw [e]

def quotientLevel (n : SimplexCategory) :
    copies X (Labels G n) ⟶ copies X (Normalized G n) :=
  Sigma.desc fun v => (a (v 0)).asHom ≫ includeCopy X (normalize v)

@[reassoc] theorem include_quotient (v : Labels G n) :
    includeCopy X v ≫ quotientLevel a n =
      (a (v 0)).asHom ≫ includeCopy X (normalize v) := Sigma.ι_comp_desc _ _

/-- Quotient map to normal forms. -/
def quotient : homogeneous G X ⟶ nerve a where
  app n := quotientLevel a n.unop
  naturality i j f := by
    change homogeneousMap X G f.unop ≫ quotientLevel a _ =
      quotientLevel a _ ≫ normalMap a f.unop
    apply Sigma.hom_ext
    intro v
    rw [include_homogeneous_assoc, include_quotient_assoc, include_quotient,
      include_normalMap, normalize_reindex, ← Category.assoc, ← End.mul_asHom, ← map_mul]
    have e : reindex f.unop (normalize v).val 0 * v 0 = reindex f.unop v 0 :=
      inv_mul_cancel_right _ _
    rw [e]

theorem deck_quotient (h : G) : deck a h ≫ quotient a = quotient a := by
  ext1 i
  apply Sigma.hom_ext
  intro v
  change includeCopy X v ≫ deckLevel a h i.unop ≫ quotientLevel a _ =
    includeCopy X v ≫ quotientLevel a i.unop
  rw [include_deckLevel_assoc, include_quotient, include_quotient, normalize_translate,
    ← Category.assoc, ← End.mul_asHom, ← map_mul]
  have e : translate h v 0 * h = v 0 := inv_mul_cancel_right _ _
  rw [e]

/-- The normal-form section in one degree. It need not be simplicial. -/
def sectionLevel (X : SFT S) (G : Type) [Group G] [Finite G] (n : SimplexCategory) :
    copies X (Normalized G n) ⟶ copies X (Labels G n) :=
  Sigma.desc fun v => includeCopy X v.val

@[reassoc] theorem include_section (v : Normalized G n) :
    includeCopy X v ≫ sectionLevel X G n = includeCopy X v.val := Sigma.ι_comp_desc _ _

theorem section_quotient (n : SimplexCategory) :
    sectionLevel X G n ≫ quotientLevel a n = 𝟙 _ := by
  apply Sigma.hom_ext
  intro v
  rw [include_section_assoc, include_quotient, v.property, map_one, End.one_asHom,
    Category.id_comp, Category.comp_id, normalize_id]

/-- On each summand, choosing the normal form acts by the initial label. -/
theorem normalize_deck (v : Labels G n) :
    includeCopy X v ≫ quotientLevel a n ≫ sectionLevel X G n =
      includeCopy X v ≫ deckLevel a (v 0) n := by
  rw [include_quotient_assoc, include_section, include_deckLevel]
  rfl

end StackMHS.ActionNerve
