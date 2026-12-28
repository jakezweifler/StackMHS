module

public import StackMHS.Duality.GermNaturalityBetti
public import StackMHS.Hodge.SimplicialPairDescent

/-!
# Germs and simplicial augmentations

For a map of complexes to the invariant cochains, recognizing it as the
pullback of cochains on an augmentation only requires checking the
ambient vertex. The resulting comparison uses the augmentation map of
mixed Hodge structures, for both absolute and relative cohomology.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Betti
open StackMHS.Descent StackMHS.Descent.SimplicialCell
open scoped Simplicial

namespace StackMHS.Betti.GermSum.Naturality

section Abstract

variable {C : Type*} [Category* C] (F : C ⥤ TopCat.{0})

theorem single_symm (X : C) (i : ℤ) (x : (cochains (F.obj X)).H i) :
    germIso F _ i ((Cell.singleS F ℚ i X).symm (Zone.allEquiv.symm x)) =
      (Cell.cohSingleIso (diagram F) X).inv.H i x := by
  apply (Cx.iso_qiso (Cell.cohSingleIso (diagram F) X) i).1
  erw [Cx.iso_inv_hom_H_apply]
  have h := Cx.square_H_apply (Cell.cohSingleIso_nat _ (.ofNatTrans (toGerms F)) X)
    ((Cell.cohSingleIso (via F ℚ) X).inv.H i (Zone.allEquiv.symm x))
  erw [Cx.iso_inv_hom_H_apply] at h
  exact h.trans (Zone.allEquiv.apply_symm_apply x)

theorem pair_symm {Y X : C} (f : Y ⟶ X) (i : ℤ) (x : (Zone.allRel ℚ (F.map f).hom).H i) :
    germIso F _ i ((Cell.pairS F ℚ i f).symm ((Zone.relEquiv _).symm x)) =
      (Cell.cohPairIso (diagram F) f).inv.H i x := by
  apply (Cx.iso_qiso (Cell.cohPairIso (diagram F) f) i).1
  erw [Cx.iso_inv_hom_H_apply]
  have h := Cx.square_H_apply (Cell.cohPairIso_nat _ f (.ofNatTrans (toGerms F)))
    ((Cell.cohPairIso (via F ℚ) f).inv.H i ((Zone.relEquiv (F.map f).hom).symm x))
  erw [Cx.iso_inv_hom_H_apply] at h
  exact h.trans ((Zone.relEquiv (F.map f).hom).apply_symm_apply x)

end Abstract

variable {S : Scheme.{0}} (s : S.pt ℂ) {Z : Cx.{0}}

abbrev vertex (X : SimplicialObject.Augmented (SFT S)) :=
  (X.hom.app (op ⦋0⦌)).an s

theorem ordinary_augmentation (X : SimplicialObject.Augmented (SFT S))
    (f : Z ⟶ₖ invariant s X.left) (g : Z ⟶ₖ cochains (X.right.pt s))
    (h : ∀ i z, (pull (vertex s X)).f i (g.f i z) = (rows s X.left).val (f.f i z))
    (i : ℤ) (z : Z.H i) :
    SimplicialBetti.comparisonS (SFT.anFunctor s) ℚ i X (Zone.allEquiv.symm (g.H i z)) =
      toOrdinary s X.left i (f.H i z) := by
  let F := SFT.anFunctor s
  let n := stableLevel 0 i
  have e : (totalMap (diagram F) X n).comp g =
      (fromInvariant (diagram F) (augment X.left) n).comp f := by
    refine Cx.Hom.ext fun j x => ?_
    erw [Cx.Hom.comp_f, Cx.Hom.comp_f, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply]
    refine eq_of_supported_zero (diagram F) X (supported_totalMap _ _ _)
      (supported_fromInvariant _ (augment X.left) _) ?_
    erw [val_totalMap, val_fromInvariant]
    exact h j x
  apply (germIso F (obj n X.left) i).injective
  rw [toOrdinary, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  erw [SimplicialBetti.comparisonS_apply, germIso_natural, single_symm]
  have e' := Cx.square_H_apply e z
  change ((Cell.pull (diagram F) (augmentation X n)).comp
    (Cell.cohSingleIso (diagram F) X.right).inv).H i (g.H i z) = _ at e'
  erw [Cx.Hom.comp_H, AddMonoidHom.comp_apply] at e'
  exact e'

section

variable {C : Type*} [Category* C] (F : C ⥤ TopCat.{0}) {Y X : C} (f : Y ⟶ X)

abbrev singleFiber :
    Cx.fiber ((diagram F).map f.op) ⟶ₖ Cx.fiber (Cell.pull (diagram F) (Cell.singleMap f)) :=
  (Cx.fiber.mapIso (Cell.cohSingleIso (diagram F) X)
    (Cell.cohSingleIso (diagram F) Y) (Cell.cohSingleIso_naturality (diagram F) f).symm).inv

theorem pair_to_fiber (i : ℤ) (x : (Zone.allRel ℚ (F.map f).hom).H i) :
    (Cell.pairS F ℚ i f).symm ((Zone.relEquiv _).symm x) =
      coneEquiv F (Cell.singleMap f) i ((singleFiber F f).H i x) := by
  apply (coneEquiv F (Cell.singleMap f) i).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  let e := Cell.cohConeIso (diagram F) (Cell.singleMap f)
  change e.hom.H i (germIso F _ i ((Cell.pairS F ℚ i f).symm ((Zone.relEquiv _).symm x))) = _
  erw [pair_symm]
  change e.hom.H i ((e.inv.comp (singleFiber F f)).H i x) = _
  erw [Cx.Hom.comp_H, AddMonoidHom.comp_apply, Cx.iso_inv_hom_H_apply]

end

variable {K : Type} [Field K] (t : K →+* ℂ)
    (P : SimplicialPair.Augmented K)

abbrev baseClosed := P.hom.right.an (Sp.pt t)
abbrev resolution := (SimplicialPair.drop K).obj P

theorem augSquare (n : ℕ) :
    augmentation P.left n ≫ Cell.singleMap P.hom.right =
      SimplicialCell.map n P.hom.left ≫ augmentation P.right n :=
  (augmentation_natural n P.hom).symm

abbrev augmentFiber (n : ℕ) :=
  Cx.fiber.map _ _ (Cell.pull_square (diagram (SFT.anFunctor (Sp.pt t))) _ _ _ _ (augSquare P n))

variable (f : Z ⟶ₖ Relative.invariant (Sp.pt t) (resolution P))
    (g : Z ⟶ₖ (vanishing (Set.range (baseClosed t P))).cx)
    (h : ∀ i z, (pull (vertex (Sp.pt t) P.right)).f i
      ((vanishing _).val (g.f i z)) = (relVal (Sp.pt t) (resolution P)).f i (f.f i z))

include h in
theorem relative_augmentation_cochain (n : ℕ) :
    (augmentFiber t P n).comp ((singleFiber (SFT.anFunctor (Sp.pt t)) P.hom.right).comp
      ((toRelative (baseClosed t P)).comp g)) =
      (Relative.comparison (Sp.pt t) (resolution P) n).comp f := by
  let F := SFT.anFunctor (Sp.pt t)
  refine Cx.Hom.ext fun j x => ?_
  have he (i) (y : Z.E i) :
      Cx.fiber.fst ((toRelative (baseClosed t P)).f i (g.f i y)) =
        (vanishing _).val (g.f i y) := rfl
  have hs (i) (y : Z.E i) :
      Cx.fiber.snd ((toRelative (baseClosed t P)).f i (g.f i y)) = 0 := rfl
  simp only [Cx.Hom.comp_f, AddMonoidHom.comp_apply]
  refine Cx.fiber.ext ?_ ?_
  · erw [augmentFiber, Cx.fiber.fst_map, singleFiber, Cx.fiber.mapIso_inv, Cx.fiber.fst_map, he]
    change (totalMap (diagram F) P.right n).f j ((vanishing _).val (g.f j x)) = _
    refine eq_of_supported_zero (diagram F) P.right (supported_totalMap _ _ _) ?_ ?_
    · intro k q hk
      erw [Relative.comparison_fst, supported_fromInvariant _ _ _ _ _ hk]
      exact map_zero _
    · erw [val_totalMap, Relative.comparison_fst, val_fromInvariant]
      exact h j x
    · exact Cx.square_inv _ _ (Cell.cohSingleIso_naturality (diagram F) P.hom.right).symm
  · erw [augmentFiber, Cx.fiber.snd_map, singleFiber, Cx.fiber.mapIso_inv, Cx.fiber.snd_map,
      hs, map_zero, map_zero, Relative.comparison_snd]
    exact Cx.square_inv _ _ (Cell.cohSingleIso_naturality (diagram F) P.hom.right).symm

include h in
theorem relative_augmentation (i : ℤ) (z : Z.H i) :
    MHSCat.hom ((SimplicialPair.comparison t i).app (op P))
      ((Zone.relEquiv (baseClosed t P)).symm ((toRelative _).H i (g.H i z))) =
      toPair t (resolution P) i (f.H i z) := by
  let F := SFT.anFunctor (Sp.pt t)
  let n := stableLevel 0 i
  have e := Cx.square_H_apply (relative_augmentation_cochain t P f g h n) z
  erw [Cx.Hom.comp_H, Cx.Hom.comp_H, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply] at e
  let y := (toRelative (baseClosed t P)).H i (g.H i z)
  let M := cellMHS (Cell.pair P.hom.right) t i
  let a := Cell.pairB (Sp.pt t) ℚ i P.hom.right
  change Cell.pullS F ℚ i (Cell.coneMap _ _ _ _ (augSquare P n))
    (M.transportFrom a ((Zone.relEquiv _).symm y)) = _
  rw [M.transportFrom_apply]
  erw [pair_to_fiber, coneEquiv_natural, e]
  rfl

end StackMHS.Betti.GermSum.Naturality
