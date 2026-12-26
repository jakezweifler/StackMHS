module

public import StackMHS.Weights.ConvergenceCechPower

/-!
# The actual pullback pair at the start of a Čech nerve

For any contravariant functor, the equalizer condition over the first
two levels of a Čech nerve gives the matching condition on the source
and its fiber square. Face zero forgets the first projection, so the
two comparison maps are ordered second, first.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial

namespace StackMHS.Weights.CechPower

open Descent.CechBaseChange

variable {C D : Type*} [Category* C] [HasFiniteLimits C] [Category* D]
  {A B : C} (p : A ⟶ B)

/-- The Čech power with two factors, viewed as the ordinary pullback. -/
def pairIso : (nerve p) _⦋1⦌ ≅ pullback p p where
  hom := pullback.lift (proj p _ 0) (proj p _ 1)
    ((proj_comp p _ 0).trans (proj_comp p _ 1).symm)
  inv := lift p _ (pullback.fst p p ≫ p) ![pullback.fst p p, pullback.snd p p] (by
    intro j
    change Fin 2 at j
    fin_cases j
    · rfl
    · exact pullback.condition.symm)
  hom_inv_id := by
    apply hom_ext p _
    · rw [Category.assoc, lift_base, pullback.lift_fst_assoc, proj_comp, Category.id_comp]
    · intro j
      rw [Category.assoc, lift_proj, Category.id_comp]
      change Fin 2 at j
      fin_cases j
      · exact pullback.lift_fst ..
      · exact pullback.lift_snd ..
  inv_hom_id := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, lift_proj, Category.id_comp]
      rfl
    · rw [Category.assoc, pullback.lift_snd, lift_proj, Category.id_comp]
      rfl

@[reassoc]
theorem face_zero_pair :
    (nerve p).δ (0 : Fin 2) ≫ (zeroIso p).hom = (pairIso p).hom ≫ pullback.snd p p := by
  refine Eq.trans ?_ (pullback.lift_snd _ _ _).symm
  exact WidePullback.lift_π _ _ _ _ (0 : Fin 1)

@[reassoc]
theorem face_one_pair :
    (nerve p).δ (1 : Fin 2) ≫ (zeroIso p).hom = (pairIso p).hom ≫ pullback.fst p p := by
  refine Eq.trans ?_ (pullback.lift_fst _ _ _).symm
  exact WidePullback.lift_π _ _ _ _ (0 : Fin 1)

variable (F : Cᵒᵖ ⥤ D)

theorem pullback_condition :
    F.map p.op ≫ F.map (pullback.snd p p).op = F.map p.op ≫ F.map (pullback.fst p p).op := by
  rw [← F.map_comp, ← F.map_comp, ← op_comp, ← op_comp, pullback.condition]

/-- The matching fork on the given cover, with its actual pullback maps. -/
abbrev pullbackFork :
    Fork (F.map (pullback.snd p p).op) (F.map (pullback.fst p p).op) :=
  Fork.ofι (F.map p.op) (pullback_condition p F)

/-- A limit of the augmented Čech fork yields a limit for the pullback fork. -/
def pullbackIsLimit (h : F.map (base p (op ⦋0⦌)).op ≫ F.map ((nerve p).δ (0 : Fin 2)).op =
    F.map (base p (op ⦋0⦌)).op ≫ F.map ((nerve p).δ (1 : Fin 2)).op)
    (hl : IsLimit (Fork.ofι _ h)) : IsLimit (pullbackFork p F) := by
  refine (Fork.isLimitEquivOfIsos (pullbackFork p F) (Fork.ofι _ h)
    (F.mapIso (zeroIso p).op) (F.mapIso (pairIso p).op) (Iso.refl _) ?_ ?_ ?_).symm hl
  · change F.map (zeroIso p).hom.op ≫ F.map ((nerve p).δ (0 : Fin 2)).op =
      F.map (pullback.snd p p).op ≫ F.map (pairIso p).hom.op
    rw [← F.map_comp, ← F.map_comp, ← op_comp, ← op_comp, face_zero_pair]
  · change F.map (zeroIso p).hom.op ≫ F.map ((nerve p).δ (1 : Fin 2)).op =
      F.map (pullback.fst p p).op ≫ F.map (pairIso p).hom.op
    rw [← F.map_comp, ← F.map_comp, ← op_comp, ← op_comp, face_one_pair]
  · change 𝟙 _ ≫ F.map (base p (op ⦋0⦌)).op = F.map p.op ≫ F.map (proj p (op ⦋0⦌) 0).op
    rw [Category.id_comp, ← F.map_comp, ← op_comp, proj_comp]

/-- Transport the matching condition along a natural comparison of theories. -/
def pullbackIsLimitOfIso {G : Cᵒᵖ ⥤ D} (e : F ≅ G)
    (h : IsLimit (pullbackFork p F)) : IsLimit (pullbackFork p G) :=
  Fork.isLimitOfIsos _ h _ (e.app (op A)) (e.app (op (pullback p p))) (e.app (op B))
    (e.hom.naturality _).symm (e.hom.naturality _).symm (e.hom.naturality _).symm

end StackMHS.Weights.CechPower
