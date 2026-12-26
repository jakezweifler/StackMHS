module

public import StackMHS.Hodge.FiniteTransferSupport
public import Mathlib.CategoryTheory.Limits.Shapes.SplitEqualizer

/-!
# Split Čech equalizers for relative cohomology and compact supports

Use the normalized transfer first on a cover and then on its pullback
to itself. The identity for a split equalizer is exactly cartesian
base change. Mathlib's split equalizer can be transported by any functor,
including the weight and Hodge filtrations.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace StackMHS.Betti.FiniteTransfer

section Squares

variable {C : Type*} [Category* C] [HasPullbacks C] {A D E X : C}
    {u : D ⟶ X} {v : A ⟶ E} {p : E ⟶ X} {q : A ⟶ D} (sq : IsPullback v q p u)

/-- The induced map between the two kernel pairs. -/
def kernelMap : pullback q q ⟶ pullback p p :=
  pullback.lift (pullback.fst _ _ ≫ v) (pullback.snd _ _ ≫ v)
    (by rw [Category.assoc, Category.assoc, sq.w, pullback.condition_assoc])

@[reassoc] theorem kernelMap_fst :
    kernelMap sq ≫ pullback.fst p p = pullback.fst q q ≫ v :=
  pullback.lift_fst ..

@[reassoc] theorem kernelMap_snd :
    kernelMap sq ≫ pullback.snd p p = pullback.snd q q ≫ v :=
  pullback.lift_snd ..

theorem kernelSquare :
    IsPullback (kernelMap sq) (pullback.snd q q) (pullback.snd p p) v := by
  refine IsPullback.of_right ?_ (kernelMap_snd sq) (IsPullback.of_hasPullback p p)
  rw [kernelMap_fst, sq.w]
  exact (IsPullback.of_hasPullback q q).paste_horiz sq

end Squares

section Geometry

variable {S : Scheme.{0}} {A D E X : SFT S}
    {u : D ⟶ X} {v : A ⟶ E} {p : E ⟶ X} {q : A ⟶ D} (sq : IsPullback v q p u)

include sq in
theorem surjective_of_cart [Surjective p.hom] : Surjective q.hom :=
  MorphismProperty.of_isPullback (P := @Surjective) (SFT.isPullback_hom sq) inferInstance

end Geometry

section Relative

variable {K : Type} [Field K] (s : K →+* ℂ) (i : ℤ) {A D E X : SchFT K}
    {u : D ⟶ X} {v : A ⟶ E} {p : E ⟶ X} {q : A ⟶ D}
    [IsProper p.hom] [Etale p.hom] [Surjective p.hom] (sq : IsPullback v q p u)

/-- Descent of relative cohomology in mixed Hodge structures for a
proper étale cover and the induced cover of a second scheme over it. -/
def relativeSplitEqualizer :
    IsSplitEqualizer
      (MHSCat.ofHom (relativePull s i (kernelMap sq) v (pullback.fst p p)
        (pullback.fst q q) (kernelMap_fst sq).symm))
      (MHSCat.ofHom (relativePull s i (kernelMap sq) v (pullback.snd p p)
        (pullback.snd q q) (kernelMap_snd sq).symm))
      (MHSCat.ofHom (relativePull s i v u p q sq.w.symm)) := by
  have := proper_of_cart (IsPullback.of_hasPullback p p)
  have := etale_of_cart (IsPullback.of_hasPullback p p)
  have := surjective_of_cart (IsPullback.of_hasPullback p p)
  refine ⟨MHSCat.ofHom (relativeMorphism s sq i),
    MHSCat.ofHom (relativeMorphism s (kernelSquare sq) i), ?_,
    relativeMorphism_pull s sq i, relativeMorphism_pull s (kernelSquare sq) i, ?_⟩
  · change MHS.Hom.comp _ _ = MHS.Hom.comp _ _
    rw [relativePull_comp, relativePull_comp]
    congr 1 <;> exact pullback.condition
  · exact relativeMorphism_baseChange s sq i (kernelSquare sq) (kernelMap_fst sq).symm
      sq.w.symm (IsPullback.of_hasPullback p p) (IsPullback.of_hasPullback q q)

end Relative
end StackMHS.Betti.FiniteTransfer

namespace StackMHS.ProperPair

open Betti Betti.FiniteTransfer

section Geometry

variable {S : Scheme.{0}} {U V : SFT S} {M : ProperPair U} {N : ProperPair V}
    {p : M.ambient ⟶ N.ambient} {q : M.boundary ⟶ N.boundary} {g : U ⟶ V}
    [IsProper p.hom] (sq : IsPullback M.inclusion q p N.inclusion)
    (ho : IsPullback M.j g p N.j)

private theorem kernelRange {A B E X : SFT S} {v : A ⟶ E} {q : A ⟶ B} {p : E ⟶ X}
    {u : B ⟶ X} (h : IsPullback v q p u) :
    Set.range v.hom = p.hom ⁻¹' Set.range u.hom := by
  have t := SFT.isPullback_hom h
  rw [← Scheme.Pullback.range_fst, ← t.isoPullback_hom_fst, Scheme.Hom.comp_base,
    TopCat.coe_comp, Set.range_comp, Set.range_eq_univ.mpr t.isoPullback.hom.surjective,
    Set.image_univ]

/-- The proper-pair model for the first Čech power. -/
abbrev kernelPair : ProperPair (pullback g g) where
  ambient := pullback p p
  proper := by
    have := proper_of_cart (IsPullback.of_hasPullback p p)
    rw [← (pullback.snd p p).over]
    infer_instance
  j := kernelMap ho
  isOpen := MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    (SFT.isPullback_hom (kernelSquare ho)).flip inferInstance
  boundary := pullback q q
  inclusion := kernelMap sq
  isClosed := MorphismProperty.of_isPullback (P := @IsClosedImmersion)
    (SFT.isPullback_hom (kernelSquare sq)).flip inferInstance
  complement := by
    rw [kernelRange (kernelSquare sq), kernelRange (kernelSquare ho), M.complement]
    rfl

end Geometry

variable {K : Type} [Field K] (s : K →+* ℂ) (i : ℤ)
    {U V : SchFT K} {M : ProperPair U} {N : ProperPair V}
    {p : M.ambient ⟶ N.ambient} {q : M.boundary ⟶ N.boundary} {g : U ⟶ V}
    [IsProper p.hom] [Etale p.hom] [Surjective p.hom] [IsProper g.hom]
    (sq : IsPullback M.inclusion q p N.inclusion) (ho : IsPullback M.j g p N.j)

local instance fstProper {A B : SchFT K} (p : A ⟶ B) [IsProper p.hom] :
    IsProper (pullback.fst p p).hom :=
  proper_of_cart (IsPullback.of_hasPullback p p).flip

local instance sndProper {A B : SchFT K} (p : A ⟶ B) [IsProper p.hom] :
    IsProper (pullback.snd p p).hom :=
  proper_of_cart (IsPullback.of_hasPullback p p)

variable [Nonempty (Compactification U)] [Nonempty (Compactification V)]
    [Nonempty (Compactification (pullback g g))]

/-- A splitting of the Čech equalizer of compactly supported cohomology.
The proper étale surjection of ambient schemes and the cartesian squares
for the open parts and boundaries are explicit inputs. -/
def supportSplitEqualizer :
    IsSplitEqualizer (properPull s i (pullback.fst g g)) (properPull s i (pullback.snd g g))
      (properPull s i g) := by
  let P := kernelPair sq ho
  have hP : IsPullback P.inclusion (pullback.snd q q) (pullback.snd p p) M.inclusion :=
    kernelSquare sq
  have := etale_of_cart (IsPullback.of_hasPullback p p)
  have := surjective_of_cart (IsPullback.of_hasPullback p p)
  refine ⟨supportTransfer s i sq, supportTransfer s i hP, ?_,
    properPull_transfer s i sq ho.w, properPull_transfer s i hP (kernelMap_snd ho), ?_⟩
  · rw [← properPull_comp, ← properPull_comp]
    congr 1
    exact pullback.condition
  · let a : P.arrow ⟶ M.arrow :=
      Arrow.homMk (pullback.fst q q) (pullback.fst p p) (kernelMap_fst sq).symm
    let b := arrowOfSquare sq
    exact supportTransfer_baseChange s i sq hP a b (IsPullback.of_hasPullback p p)
      (IsPullback.of_hasPullback q q) (pullback.fst g g) g (kernelMap_fst ho) ho.w

end StackMHS.ProperPair
