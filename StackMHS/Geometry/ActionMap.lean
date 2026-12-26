module

public import StackMHS.Geometry.ActionSplit

/-!
# Equivariant maps of action nerves

A homomorphism φ and a φ-equivariant map of schemes give maps on both
homogeneous and normalized coordinates. The quotient and the augmentation
commute with these maps. No freeness or injectivity is required.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace StackMHS.ActionNerve

variable {G H L : Type} [Group G] [Group H] [Group L] {n : SimplexCategory}
    (φ : G →* H)

/-- Apply the group homomorphism to each label. -/
def mapLabels (v : Labels G n) : Labels H n := φ ∘ v

def mapNormalized (v : Normalized G n) : Normalized H n :=
  ⟨mapLabels φ v.val, by simp [mapLabels, v.property]⟩

theorem mapNormalized_normalize (v : Labels G n) :
    mapNormalized φ (normalize v) = normalize (mapLabels φ v) := by
  ext j
  simp [mapNormalized, mapLabels, normalize]

theorem mapLabels_translate (g : G) (v : Labels G n) :
    mapLabels φ (translate g v) = translate (φ g) (mapLabels φ v) := by
  ext j
  simp [mapLabels, translate]

variable [Finite G] [Finite H] [Finite L] {S : Scheme.{0}} {X Y Z : SFT S}
    (f : X ⟶ Y)

def homogeneousLevel (n : SimplexCategory) :
    copies X (Labels G n) ⟶ copies Y (Labels H n) :=
  Sigma.desc fun v => f ≫ includeCopy Y (mapLabels φ v)

@[reassoc] theorem include_homogeneousLevel (v : Labels G n) :
    includeCopy X v ≫ homogeneousLevel φ f n = f ≫ includeCopy Y (mapLabels φ v) :=
  Sigma.ι_comp_desc _ _

def homogeneousOfHom : homogeneous G X ⟶ homogeneous H Y where
  app n := homogeneousLevel φ f n.unop
  naturality i j u := by
    change homogeneousMap X G u.unop ≫ homogeneousLevel φ f _ =
      homogeneousLevel φ f _ ≫ homogeneousMap Y H u.unop
    apply Sigma.hom_ext
    intro v
    rw [include_homogeneous_assoc, include_homogeneousLevel_assoc,
      include_homogeneousLevel, include_homogeneous]
    rfl

/-- The equivariant square upstairs, including the augmentation. -/
def augmentedMap : augmented G X ⟶ augmented H Y where
  left := homogeneousOfHom φ f
  right := f
  w := by
    ext1 n
    change homogeneousLevel φ f n.unop ≫ forgetLabels H Y n.unop =
      forgetLabels G X n.unop ≫ f
    apply Sigma.hom_ext
    intro v
    rw [include_homogeneousLevel_assoc, include_forgetLabels, include_forgetLabels_assoc,
      Category.comp_id]

def mapLevel (n : SimplexCategory) :
    copies X (Normalized G n) ⟶ copies Y (Normalized H n) :=
  Sigma.desc fun v => f ≫ includeCopy Y (mapNormalized φ v)

@[reassoc] theorem include_mapLevel (v : Normalized G n) :
    includeCopy X v ≫ mapLevel φ f n = f ≫ includeCopy Y (mapNormalized φ v) :=
  Sigma.ι_comp_desc _ _

variable (a : G →* End X) (b : H →* End Y)
    (e : ∀ g, (a g).asHom ≫ f = f ≫ (b (φ g)).asHom)

/-- The simplicial map of normalized action nerves attached to (φ, f). -/
def map (a : G →* End X) (b : H →* End Y) (φ : G →* H) (f : X ⟶ Y)
    (e : ∀ g, (a g).asHom ≫ f = f ≫ (b (φ g)).asHom) : nerve a ⟶ nerve b where
  app n := mapLevel φ f n.unop
  naturality i j u := by
    change normalMap a u.unop ≫ mapLevel φ f _ = mapLevel φ f _ ≫ normalMap b u.unop
    apply Sigma.hom_ext
    intro v
    rw [include_normalMap_assoc, include_mapLevel_assoc,
      include_mapLevel, include_normalMap, mapNormalized_normalize,
      ← Category.assoc, e, Category.assoc]
    rfl

include e in
@[reassoc] theorem deck_homogeneousOfHom (g : G) :
    deck a g ≫ homogeneousOfHom φ f = homogeneousOfHom φ f ≫ deck b (φ g) := by
  ext1 n
  change deckLevel a g n.unop ≫ homogeneousLevel φ f _ =
    homogeneousLevel φ f _ ≫ deckLevel b (φ g) n.unop
  apply Sigma.hom_ext
  intro v
  rw [include_deckLevel_assoc, include_homogeneousLevel_assoc, include_homogeneousLevel,
    include_deckLevel, mapLabels_translate, ← Category.assoc, e, Category.assoc]

@[reassoc] theorem quotient_map :
    quotient a ≫ map a b φ f e = homogeneousOfHom φ f ≫ quotient b := by
  ext1 n
  change quotientLevel a n.unop ≫ mapLevel φ f _ =
    homogeneousLevel φ f _ ≫ quotientLevel b n.unop
  apply Sigma.hom_ext
  intro v
  rw [include_quotient_assoc, include_homogeneousLevel_assoc, include_mapLevel,
    include_quotient, mapNormalized_normalize, ← Category.assoc, e, Category.assoc]
  rfl

@[simp] theorem map_id :
    map a a (MonoidHom.id G) (𝟙 X) (fun _ => by simp) = 𝟙 (nerve a) := by
  ext1 n
  change mapLevel (MonoidHom.id G) (𝟙 X) n.unop = 𝟙 _
  apply Sigma.hom_ext
  intro v
  rw [include_mapLevel, Category.comp_id, Category.id_comp]
  rfl

omit [Finite G] [Finite H] [Finite L] in
theorem equivariant_comp (c : L →* End Z) (ψ : H →* L) (u : Y ⟶ Z)
    (d : ∀ h, (b h).asHom ≫ u = u ≫ (c (ψ h)).asHom)
    (e : ∀ g, (a g).asHom ≫ f = f ≫ (b (φ g)).asHom) (g : G) :
    (a g).asHom ≫ f ≫ u = (f ≫ u) ≫ (c (ψ.comp φ g)).asHom := by
  rw [← Category.assoc, e, Category.assoc, d, Category.assoc]
  rfl

@[reassoc] theorem map_comp (c : L →* End Z) (ψ : H →* L) (u : Y ⟶ Z)
    (d : ∀ h, (b h).asHom ≫ u = u ≫ (c (ψ h)).asHom) :
    map a b φ f e ≫ map b c ψ u d =
      map a c (ψ.comp φ) (f ≫ u) (equivariant_comp φ f a b c ψ u d e) := by
  ext1 n
  change mapLevel φ f n.unop ≫ mapLevel ψ u _ = mapLevel (ψ.comp φ) (f ≫ u) _
  apply Sigma.hom_ext
  intro v
  rw [include_mapLevel_assoc, include_mapLevel, include_mapLevel, Category.assoc]
  rfl

end StackMHS.ActionNerve
