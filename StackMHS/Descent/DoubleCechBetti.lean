module

public import StackMHS.Descent.CommonRefinement
public import StackMHS.Descent.DoubleCech

/-!
# Čech comparison over a common base

First compare the composite augmentations as actual morphisms of finite
cells. The signed transposition is positive at (0,0) and both possible
maps to the base vanish away from that bidegree. Therefore the two
pullbacks from the base agree on the common refinement. The resulting
comparison commutes with base pullback and satisfies the cocycle identity
whenever descent is known for the covers and their base changes.
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.ZArrow
open FreeAddCommGroup (of)
open SimplicialObject.Augmented (drop point)
open scoped Simplicial

universe u v
namespace StackMHS.Descent.DoubleCech

open CechBaseChange (nerve base)
open SimplicialCell (stableLevel)

variable {C : Type u} [Category.{v} C] [HasFiniteLimits C]
    {A B S : C} {p : A ⟶ S} {q : B ⟶ S}
    (P : Family p q) (Q : Family q p) (n : ℕ)

/-- Compare the square rectangles using the actual fiber products. -/
abbrev common : Bisimplicial.obj n n P.diagram ≅ Bisimplicial.obj n n Q.diagram :=
  Bisimplicial.commonIso n P.augmented Q.augmented (exchange P Q)

/-- The map from the double Čech complex to the common base. -/
def toBase : Bisimplicial.obj n n P.diagram ⟶ Cell.single S :=
  Bisimplicial.augmentation P.augmented n n ≫
    SimplicialCell.augmentation (Arrow.mk p).augmentedCechNerve n

abbrev origin (n : ℕ) : (Bisimplicial.obj n n P.diagram).ι :=
  ⟨(0 : Fin (n+1)), (0 : Fin (n+1))⟩

theorem common_hom_origin :
    (common P Q n).hom.Row (origin P n) (origin Q n)
      (of (swap P Q (op ⦋0⦌) (op ⦋0⦌)).hom) := by
  have h := (Bisimplicial.transpose_hom_row n n P.diagram 0 0).comp
    (Bisimplicial.map_row n n (exchange P Q).hom 0 0)
  erw [show Bisimplicial.koszul (0 : Fin (n+1)) (0 : Fin (n+1)) = 1 from Cx.sign_zero,
    one_smul, id_comp] at h
  exact h

theorem toBase_origin :
    (toBase P n).f (origin P n) () = of (P.fst (op ⦋0⦌) (op ⦋0⦌) ≫ base p (op ⦋0⦌)) := by
  unfold toBase origin
  erw [(Bisimplicial.augmentation_row n n P.augmented 0 0).comp_entry,
    SimplicialCell.augmentation_zero, SimplicialCell.augmentation_zero]
  unfold SimplicialCell.epsilon
  erw [of_comp_of]
  rfl

theorem origin_of_deg_zero (i : (Bisimplicial.obj n n P.diagram).ι)
    (hi : (Bisimplicial.obj n n P.diagram).deg i = 0) : i = origin P n := by
  obtain ⟨i,j⟩ := i
  change Fin (n+1) at i
  change Fin (n+1) at j
  change (i.val : ℤ) + j.val = 0 at hi
  obtain rfl : i = 0 := by apply Fin.ext; change i.val = 0; omega
  obtain rfl : j = 0 := by apply Fin.ext; change j.val = 0; omega
  rfl

/-- Both routes from the common rectangle to the base agree before any
cohomology realization. -/
theorem common_toBase : (common P Q n).hom ≫ toBase Q n = toBase P n := by
  apply Cell.Hom.ext
  intro i j
  cases j
  by_cases h : (Bisimplicial.obj n n P.diagram).deg i = 0
  · rw [origin_of_deg_zero P n i h, (common_hom_origin P Q n).comp_entry,
      toBase_origin, toBase_origin]
    erw [of_comp_of]
    erw [swap_fst_assoc]
    exact congrArg of (P.isPullback (op ⦋0⦌) (op ⦋0⦌)).w.symm
  · exact (((common P Q n).hom ≫ toBase Q n).f_deg i () h).trans
      ((toBase P n).f_deg i () h).symm

section Betti

open OAI.NumberTheory.Transcendence.Betti

variable (F : C ⥤ TopCat.{0}) (R : Type) [Ring R] (a : ℤ)

/-- Pullback on the ordinary Čech nerve for an arrow. -/
abbrev fromBase (p : A ⟶ S) :=
  SimplicialBetti.comparisonS F R a (Arrow.mk p).augmentedCechNerve

/-- Pullback to the double Čech rectangle by its row augmentations. -/
abbrev fromFirst (P : Family p q) :=
  Bisimplicial.comparisonS F R a P.augmented

theorem fromFirst_fromBase (x : cohom R (F.obj S) a) :
    fromFirst F R a P (fromBase F R a p x) =
      Cell.pullS F R a (toBase P (stableLevel 0 a)) ((Cell.singleS F R a S).symm x) :=
  (Cell.pullS_comp_apply F R a
    (Bisimplicial.augmentation P.augmented (stableLevel 0 a) (stableLevel 0 a))
    (SimplicialCell.augmentation (Arrow.mk p).augmentedCechNerve (stableLevel 0 a))
    ((Cell.singleS F R a S).symm x)).symm

/-- Agreement of the two routes for singular cohomology. -/
theorem common_fromBase (x : cohom R (F.obj S) a) :
    Cell.pullS F R a (common P Q (stableLevel 0 a)).hom
      (fromFirst F R a Q (fromBase F R a q x)) =
    fromFirst F R a P (fromBase F R a p x) := by
  let n := stableLevel 0 a
  let y := (Cell.singleS F R a S).symm x
  exact (congrArg (Cell.pullS F R a (common P Q n).hom)
    (fromFirst_fromBase Q F R a x)).trans
    ((Cell.pullS_comp_apply F R a (common P Q n).hom (toBase Q n) y).symm.trans
      ((congrArg (fun g => Cell.pullS F R a g y) (common_toBase P Q n)).trans
        (fromFirst_fromBase P F R a x).symm))

/-- Compare the two Čech nerves using just descent for the rows, i.e. for
the chosen base changes. -/
def transfer (hp : Function.Bijective (fromFirst F R a P))
    (hq : Function.Bijective (fromFirst F R a Q)) :
    SimplicialBetti.HS F R (nerve q) a ≃ₗ[R] SimplicialBetti.HS F R (nerve p) a :=
  Bisimplicial.transferS P.augmented Q.augmented (exchange P Q) F R a hp hq

theorem transfer_fromBase (hp : Function.Bijective (fromFirst F R a P))
    (hq : Function.Bijective (fromFirst F R a Q)) (x : cohom R (F.obj S) a) :
    transfer P Q F R a hp hq (fromBase F R a q x) = fromBase F R a p x := by
  exact hp.1 ((Bisimplicial.comparisonS_transferS P.augmented Q.augmented
    (exchange P Q) F R a hp hq (fromBase F R a q x)).trans
      (common_fromBase P Q F R a x))

/-- When pullback from the second cover's base is surjective, transfer
does not depend on the chosen representatives of the fiber products. -/
theorem transfer_independent (P' : Family p q) (Q' : Family q p)
    (hp : Function.Bijective (fromFirst F R a P))
    (hq : Function.Bijective (fromFirst F R a Q))
    (hp' : Function.Bijective (fromFirst F R a P'))
    (hq' : Function.Bijective (fromFirst F R a Q'))
    (h : Function.Surjective (fromBase F R a q)) :
    transfer P Q F R a hp hq = transfer P' Q' F R a hp' hq' := by
  apply LinearEquiv.ext
  intro y
  obtain ⟨x,rfl⟩ := h y
  exact (transfer_fromBase P Q F R a hp hq x).trans
    (transfer_fromBase P' Q' F R a hp' hq' x).symm

/-- The cocycle identity for three covers. The source needs only surjective
comparison with the common base. -/
theorem transfer_cocycle {D : C} {r : D ⟶ S}
    (U : Family q r) (V : Family r q) (L : Family p r) (M : Family r p)
    (hp : Function.Bijective (fromFirst F R a P))
    (hq : Function.Bijective (fromFirst F R a Q))
    (hu : Function.Bijective (fromFirst F R a U))
    (hv : Function.Bijective (fromFirst F R a V))
    (hl : Function.Bijective (fromFirst F R a L))
    (hm : Function.Bijective (fromFirst F R a M))
    (h : Function.Surjective (fromBase F R a r)) :
    (transfer U V F R a hu hv).trans (transfer P Q F R a hp hq) =
      transfer L M F R a hl hm := by
  apply LinearEquiv.ext
  intro y
  obtain ⟨x,rfl⟩ := h y
  exact (congrArg (transfer P Q F R a hp hq) (transfer_fromBase U V F R a hu hv x)).trans
    ((transfer_fromBase P Q F R a hp hq x).trans (transfer_fromBase L M F R a hl hm x).symm)

/-- For a specified refinement over the identity, the indirect comparison
equals pullback along its levelwise map of Čech nerves. -/
theorem pullS_eq_transfer (f : Arrow.mk p ⟶ Arrow.mk q) (e : f.right = 𝟙 S)
    (hp : Function.Bijective (fromFirst F R a P))
    (hq : Function.Bijective (fromFirst F R a Q))
    (h : Function.Surjective (fromBase F R a q)) :
    SimplicialBetti.pullS F R a (Arrow.mapCechNerve f) =
      (transfer P Q F R a hp hq).toLinearMap := by
  apply LinearMap.ext
  intro y
  obtain ⟨x,rfl⟩ := h y
  refine Eq.trans ?_ (transfer_fromBase P Q F R a hp hq x).symm
  refine (SimplicialBetti.comparisonS_natural F R a (Arrow.mapAugmentedCechNerve f) x).trans ?_
  change fromBase F R a p (Betti.pullH R (F.map f.right).hom a x) = fromBase F R a p x
  erw [e, F.map_id]
  exact congrArg (fromBase F R a p) (DFunLike.congr_fun (Betti.pullH_id (X := F.obj S) R a) x)

end Betti

end StackMHS.Descent.DoubleCech
