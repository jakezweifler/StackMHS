import StackMHS.Descent.GroupoidMorita
import StacksFrontier.AlgebraicGeometry.Groupoids.CechGroupoid

open CategoryTheory Limits Opposite AlgebraicGeometry Stacks.Groupoids
open AlgebraicGeometry.GroupoidScheme (restrict)
open StackMHS.Descent
open StackMHS.Descent.Groupoid

#check @TwoIso.homotopic
#check @pullB_eq_of_twoIso
#check @bijective_nerveMap_of_section
#check @bijective_of_morita

#print axioms compFullyFaithful
#print axioms StackMHS.Descent.Groupoid.arrow_ext
#print axioms lift_arrow
#print axioms lift_hom
#print axioms section_hom
#print axioms section_nerveMap
#print axioms homotopy_inverse_nerveMap
#print axioms transported_arrow
#print axioms conjugate
#print axioms conjugate_evaluation
#print axioms conjugateFullyFaithful
#print axioms TwoIso.refl
#print axioms TwoIso.target_ext
#print axioms conjugateTwoIso
#print axioms TwoIso.eq_conjugate
#print axioms TwoIso.precomp
#print axioms TwoIso.evaluation
#print axioms factor_twoIso
#print axioms endpoint_homotopy
#print axioms TwoIso.homotopic
#print axioms pullB_eq_of_twoIso
#print axioms bijective_nerveMap_of_section
#print axioms identitySection_mapObjects
#print axioms transporter_source
#print axioms project_mapObjects
#print axioms project_smooth
#print axioms project_surjective
#print axioms projectFullyFaithful
#print axioms projectTwoIso
#print axioms bijective_of_morita

variable {S : Scheme.{0}} {G H : GroupoidScheme S}
    [IsSFT G.objects.hom] [IsSFT G.arrows.hom] [IsSFT H.objects.hom] [IsSFT H.arrows.hom]

/-- Conjugating a groupoid morphism does not change integral cohomology. -/
example (f : GroupoidScheme.Hom G H) (a : G.objects ⟶ H.arrows)
    (hs : a ≫ H.source = f.mapObjects) (s : S.pt ℂ) (i : ℤ) :
    SimplicialBetti.pullB s ℤ i (StackMHS.Descent.Groupoid.nerveMap f) =
      SimplicialBetti.pullB s ℤ i (StackMHS.Descent.Groupoid.nerveMap (conjugate f a hs)) :=
  pullB_eq_of_twoIso s ℤ i (conjugateTwoIso f a hs)

section Cech

variable {U B : Over S} (p : U ⟶ B)

local instance [IsSFT U.hom] : IsSFT (cechGroupoid p).objects.hom :=
  inferInstanceAs (IsSFT U.hom)

local instance [IsSFT U.hom] [IsSFT B.hom] : IsSFT (cechGroupoid p).arrows.hom :=
  isSFT_pullback (IsPullback.of_hasPullback p p)

private def asSection (i : B ⟶ U) : B ⟶ (cechGroupoid p).objects := i

/-- For any section of any SFT map, restricting the Čech groupoid to
this section is a Morita equivalence. Neither smoothness nor surjectivity
of the section is needed. -/
example [IsSFT U.hom] [IsSFT B.hom] (i : B ⟶ U) (hi : i ≫ p = 𝟙 _)
    (s : S.pt ℂ) (a : ℤ) :
    Function.Bijective (SimplicialBetti.pullB s ℤ a
      (StackMHS.Descent.Groupoid.nerveMap (restrict (cechGroupoid p) (asSection p i)).hom)) := by
  let X := restrict (cechGroupoid p) (asSection p i)
  let f := X.hom
  have h : IsPullback (pullback.fst f.mapObjects (cechGroupoid p).source)
      (reach f) (f.mapObjects ≫ p) p :=
    (IsPullback.of_hasPullback f.mapObjects (pullback.snd p p)).paste_vert
      (IsPullback.of_hasPullback p p).flip
  have ho : IsIso (f.mapObjects ≫ p) := by
    change IsIso (X.hom.mapObjects ≫ p)
    have hpi : asSection p i ≫ p = 𝟙 B := hi
    erw [X.mapObjects_eq, Category.assoc, hpi, Category.comp_id]
    infer_instance
  have h' := h.map (Over.forget S)
  have : Smooth (reach f).left := MorphismProperty.of_isPullback (P := @Smooth) h'
    (inferInstanceAs (Smooth ((Over.forget S).map (f.mapObjects ≫ p))))
  have : Surjective (reach f).left := MorphismProperty.of_isPullback (P := @Surjective) h'
    (inferInstanceAs (Surjective ((Over.forget S).map (f.mapObjects ≫ p))))
  exact bijective_of_morita f s ℤ a (restrictionFullyFaithful X)

end Cech
