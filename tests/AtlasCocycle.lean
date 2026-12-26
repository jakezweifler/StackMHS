import StackMHS.Descent.AtlasScheme
import StackMHS.Descent.CechBaseChange

/-! Run via `lake env lean tests/AtlasCocycle.lean`. -/

open CategoryTheory Opposite AlgebraicGeometry
open StackMHS.Descent StackMHS.Descent.Trisimplicial
open SimplicialObject.Augmented (drop point)
open scoped Simplicial

#check @Trisimplicial.obj
#check @first_square
#check @second_square
#check @third_square
#check @transfer_triangle
#check @transfer_cocycle
#check @smoothTransfer_cocycle
#check @pullB_independent
#print axioms Totalization.map_row_signed
#print axioms Bisimplicial.changeIso
#print axioms Bisimplicial.changeIso_natural
#print axioms Bisimplicial.changeIso_commonIso
#print axioms omitLast
#print axioms omitMiddle
#print axioms omitFirst
#print axioms exchange_omitLast
#print axioms first_square
#print axioms second_square
#print axioms third_square
#print axioms bijective_total_augmentation
#print axioms bijective_omitLast
#print axioms bijective_omitLast_etale
#print axioms bijective_omitLast_smooth
#print axioms triangle
#print axioms transfer_triangle
#print axioms transfer_cocycle
#print axioms SmoothCech.of_etale
#print axioms SmoothRows.bijective
#print axioms smoothTransfer
#print axioms smoothTransfer_symm
#print axioms smoothTransfer_natural
#print axioms smoothTransfer_cocycle
#print axioms bijective_pullB
#print axioms pullB_independent

noncomputable section

open CechBaseChange (nerve base proj lift)

/-- The identity Čech nerve realizes the constant diagram in any
category admitting finite limits. -/
private def identityCech {C : Type*} [Category C] [Limits.HasFiniteLimits C] (A : C) :
    SimplicialObject.Augmented.const.obj A ≅ (Arrow.mk (𝟙 A)).augmentedCechNerve := by
  let iso (i) : (nerve (𝟙 A)).obj i ≅ A := {
    hom := base (𝟙 A) i
    inv := lift (𝟙 A) i (𝟙 A) (fun _ => 𝟙 A) (fun _ => Category.id_comp _)
    hom_inv_id := by
      apply CechBaseChange.hom_ext
      · rw [Category.assoc, CechBaseChange.lift_base, Category.id_comp, Category.comp_id]
      · intro k
        rw [Category.assoc, CechBaseChange.lift_proj, Category.id_comp, Category.comp_id]
        exact (CechBaseChange.proj_comp (𝟙 A) i k).symm.trans (Category.comp_id _)
    inv_hom_id := CechBaseChange.lift_base .. }
  let h : (nerve (𝟙 A)) ≅ (SimplicialObject.const C).obj A :=
    NatIso.ofComponents iso fun f =>
      (CechBaseChange.map_base _ f).trans (Category.comp_id _).symm
  exact (Comma.isoMk h (Iso.refl _) (by
    apply NatTrans.ext
    funext i
    exact (Category.comp_id (base (𝟙 A) i)).trans (Category.comp_id _).symm) :
      (Arrow.mk (𝟙 A)).augmentedCechNerve ≅ SimplicialObject.Augmented.const.obj A).symm

variable {S : Scheme.{0}}

private theorem constantCover (A : SFT S) :
    SmoothCech (SimplicialObject.Augmented.const.obj A) := by
  let : Surjective (Arrow.mk (𝟙 A)).hom.hom := inferInstanceAs (Surjective (𝟙 A.X))
  let : Etale (Arrow.mk (𝟙 A)).hom.hom := inferInstanceAs (Etale (𝟙 A.X))
  exact SmoothCech.of_etale (Arrow.mk (𝟙 A)) (identityCech A)

/-- Repeat the nonconstant Čech direction over both outer directions. -/
private abbrev T (p : Arrow (SFT S)) : Cube (SFT S) :=
  (SimplicialObject.const _).obj (SimplicialObject.Augmented.const.obj p.augmentedCechNerve)

private abbrev X (p : Arrow (SFT S)) : Rows (SFT S) :=
  p.cechNerve ⋙ SimplicialObject.Augmented.const

variable (p : Arrow (SFT S)) [Surjective p.hom.hom] [Etale p.hom.hom]

private theorem smoothT : SmoothRows (T p ⋙ point) :=
  fun _ => SmoothCech.of_etale p (Iso.refl _)

private theorem smoothX (p : Arrow (SFT S)) : SmoothRows (X p) :=
  fun i => constantCover (p.cechNerve _⦋i⦌)

/-- Recover the comparison from a genuine Čech nerve with the constant
diagram on the scheme it covers. -/
example (s : S.pt ℂ) (a : ℤ) :
    SimplicialBetti.HB s ℚ p.cechNerve a ≃ₗ[ℚ]
      SimplicialBetti.HB s ℚ ((SimplicialObject.const _).obj p.right) a :=
  smoothTransfer s ℚ a (T p ⋙ point) (X p) (Iso.refl _) (smoothT p) (smoothX p)

private abbrev Y (p : Arrow (SFT S)) := Bisimplicial.changeAug point (T p)

private theorem smoothY (p : Arrow (SFT S)) : SmoothRows (Y p) := by
  intro i
  have e : (Y p) _⦋i⦌ ≅ SimplicialObject.Augmented.const.obj p.right :=
    Comma.isoMk (Iso.refl _) (Iso.refl _) (by
      apply NatTrans.ext
      funext j
      change 𝟙 p.right ≫ 𝟙 p.right = (𝟙 p.right ≫ 𝟙 p.right) ≫ 𝟙 p.right
      rw [Category.comp_id (𝟙 p.right ≫ 𝟙 p.right)])
  obtain ⟨f, hf, hs, ⟨ef⟩⟩ := constantCover p.right
  exact ⟨f, hf, hs, ⟨e.trans ef⟩⟩

private theorem units {C : Type*} [Category C] {A B : C} (g : A ⟶ B) :
    𝟙 A ≫ g ≫ 𝟙 B = 𝟙 A ≫ 𝟙 A ≫ g := by simp

private theorem compatible (p : Arrow (SFT S)) :
    VertexCommutes (T p) (T p) (Iso.refl _) (X p) (X p) (Iso.refl _) (Iso.refl _) (𝟙 _) := by
  apply NatTrans.ext
  funext j
  exact units ((Bisimplicial.secondVertex (T p ⋙ point) (X p) (Iso.refl _)).app j)

/-- The full cocycle for this cube holds over integral coefficients. -/
example (s : S.pt ℂ) (a : ℤ) :
    let L := smoothTransfer s ℤ a (T p ⋙ point) (X p) (Iso.refl _) (smoothT p) (smoothX p)
    L.toLinearMap.comp (SimplicialBetti.pullB s ℤ a (𝟙 p.cechNerve)) =
      (smoothTransfer s ℤ a (Y p) (Y p) (Iso.refl _) (smoothY p) (smoothY p)).toLinearMap.comp
        L.toLinearMap :=
  smoothTransfer_cocycle s ℤ a (T p) (T p) (Iso.refl _) (X p) (X p) (Iso.refl _) (Iso.refl _)
    (𝟙 _) (compatible p) (smoothT p) (smoothX p) (smoothT p) (smoothX p) (smoothY p) (smoothY p)
    (fun _ _ => SmoothCech.of_etale p (Iso.refl _))

end
