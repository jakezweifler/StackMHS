module

public import StackMHS.Geometry.Presentation
public import StacksFrontier.AlgebraicGeometry.Groupoids.CechGroupoid

/-!
# Schemes and their Čech groupoid presentations

The Čech groupoid of an identity presents a scheme. The augmentation of
the Čech groupoid of a cover is fully faithful on every test scheme, so
a smooth surjection or a split map presents the same object after
localization. This uses the Stacks groupoid built from the kernel pair.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Groupoids
open StackMHS.Descent.Groupoid

namespace StackMHS.Presentation

variable {S : Scheme.{0}} {U V X Y : Over S}

namespace Cech

variable (p : U ⟶ X) (q : V ⟶ Y) (a : U ⟶ V) (b : X ⟶ Y) (w : p ≫ b = a ≫ q)

def pairMap : pullback p p ⟶ pullback q q :=
  pullback.lift (pullback.fst p p ≫ a) (pullback.snd p p ≫ a)
    (by rw [Category.assoc, Category.assoc, ← w, pullback.condition_assoc])

set_option backward.isDefEq.respectTransparency false in
/-- A morphism of arrows gives a homomorphism of Čech groupoids. -/
def map : GroupoidScheme.Hom (cechGroupoid p) (cechGroupoid q) where
  mapObjects := a
  mapArrows := pairMap p q a b w
  map_source := pullback.lift_snd _ _ _
  map_target := pullback.lift_fst _ _ _
  map_identity := by
    apply pullback.hom_ext <;> simp [pairMap]
  map_comp := by
    intro T f g h h'
    apply pullback.hom_ext <;> simp [GroupoidScheme.compose, pairMap, cechGroupoid]

/-- A homomorphism into a Čech groupoid is determined by its map on objects. -/
theorem hom_ext {G : GroupoidScheme S} {f g : GroupoidScheme.Hom G (cechGroupoid p)}
    (e : f.mapObjects = g.mapObjects) : f = g := by
  apply CartesianOver.groupoidHom_ext _ _ e
  apply pullback.hom_ext
  · exact f.map_target.trans ((congrArg (G.target ≫ ·) e).trans g.map_target.symm)
  · exact f.map_source.trans ((congrArg (G.source ≫ ·) e).trans g.map_source.symm)

theorem point_ext {T : Over S} {x y : (cechGroupoid p).Evaluation T}
    (f g : x ⟶ y) : f = g := by
  apply GroupoidScheme.EvaluationHom.ext
  apply pullback.hom_ext
  · exact f.target_eq.trans g.target_eq.symm
  · exact f.source_eq.trans g.source_eq.symm

def augmentation : GroupoidScheme.Hom (cechGroupoid p) (cechGroupoid (𝟙 X)) :=
  map p (𝟙 X) p (𝟙 X) rfl

def fullyFaithful (T : Over S) : ((augmentation p).evaluation T).FullyFaithful where
  preimage {x y} e := by
    have h : (cechGroupoid (𝟙 X)).target = (cechGroupoid (𝟙 X)).source := by
      change pullback.fst (𝟙 X) (𝟙 X) = pullback.snd (𝟙 X) (𝟙 X)
      simpa only [Category.comp_id] using
        (pullback.condition (f := 𝟙 X) (g := 𝟙 X))
    have he : y ≫ p = x ≫ p := e.target_eq.symm.trans
      ((congrArg (e.arrow ≫ ·) h).trans e.source_eq)
    exact ⟨pullback.lift y x he, pullback.lift_snd _ _ _, pullback.lift_fst _ _ _⟩
  map_preimage f := point_ext (𝟙 X) _ _
  preimage_map f := point_ext p _ _

end Cech

variable [IsSFT U.hom] [IsSFT X.hom]

/-- The Čech presentation attached to an arrow. -/
def cech (p : U ⟶ X) : Presentation S where
  groupoid := cechGroupoid p
  objects := inferInstanceAs (IsSFT U.hom)
  arrows := isSFT_pullback (IsPullback.of_hasPullback p p)

/-- A scheme as an SFT groupoid presentation. -/
def scheme (T : SFT S) : Presentation S :=
  have : IsSFT (Over.mk T.π).hom := T.sft
  cech (𝟙 (Over.mk T.π))

def schemeMap {A B : SFT S} (f : A ⟶ B) : scheme A ⟶ scheme B :=
  Cech.map (𝟙 (Over.mk A.π)) (𝟙 (Over.mk B.π)) (Over.homMk f.hom f.over)
    (Over.homMk f.hom f.over) ((Category.id_comp _).trans (Category.comp_id _).symm)

/-- The functor of representable presentations. -/
def schemes (S : Scheme.{0}) : SFT S ⥤ Presentation S where
  obj := scheme
  map := schemeMap
  map_id X := Cech.hom_ext (𝟙 (Over.mk X.π)) (Over.OverMorphism.ext rfl)
  map_comp {_ _ Z} _ _ := Cech.hom_ext (𝟙 (Over.mk Z.π)) (Over.OverMorphism.ext rfl)

variable (p : U ⟶ X)

def cechProjection : cech p ⟶ scheme (ofOver X) := Cech.augmentation p

theorem cechProjection_refinement [Smooth p.left] [Surjective p.left] :
    refinements S (cechProjection p) :=
  ⟨⟨Cech.fullyFaithful p⟩, Or.inl ⟨inferInstanceAs (Smooth p.left),
    inferInstanceAs (Surjective p.left)⟩⟩

theorem cechProjection_split (b : X ⟶ U) (h : b ≫ p = 𝟙 X) :
    refinements S (cechProjection p) :=
  ⟨⟨Cech.fullyFaithful p⟩, Or.inr ⟨b, h⟩⟩

def cechIso [Smooth p.left] [Surjective p.left] :
    (Presentation.project _).obj (cech p) ≅ (Presentation.project _).obj (scheme (ofOver X)) :=
  Localization.Construction.wIso (cechProjection p) (cechProjection_refinement p)

end StackMHS.Presentation
