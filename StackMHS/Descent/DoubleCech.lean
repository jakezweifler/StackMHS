module

public import StackMHS.Descent.CechBaseChange

/-!
# A common bisimplicial refinement of two Čech nerves

Over the i-th Čech power of p, form the Čech nerve of the base change of q.
The (i,j)-entry is the fiber product of the respective Čech powers over the
common target. Switching the roles of p and q therefore gives isomorphic
bisimplicial diagrams after transposition. We allow arbitrary choices of
representatives for the pullbacks, with the canonical choice as a special case.
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite
open SimplicialObject.Augmented (drop point)

universe u v
namespace StackMHS.Descent.DoubleCech

open CechBaseChange (nerve base map_base changeBase)

variable {C : Type u} [Category.{v} C] [HasFiniteLimits C]
    {A B S : C} (p : A ⟶ S) (q : B ⟶ S)

/-- A choice of representatives for the pullback of q along every Čech power of p. -/
structure Family where
  space (i : SimplexCategoryᵒᵖ) : C
  over (i) : space i ⟶ (nerve p).obj i
  toCover (i) : space i ⟶ B
  cart (i) : IsPullback (over i) (toCover i) (base p i) q

/-- The canonical family uses the chosen binary pullbacks in C. -/
def canonical : Family p q where
  space i := pullback (base p i) q
  over i := pullback.fst (base p i) q
  toCover i := pullback.snd (base p i) q
  cart _ := IsPullback.of_hasPullback _ _

variable {p q} (P : Family p q) (Q : Family q p)

namespace Family

variable {i j k : SimplexCategoryᵒᵖ}

/-- Restricting the first set of indices keeps the point over the other cover. -/
def along (f : i ⟶ j) : P.space i ⟶ P.space j :=
  (P.cart j).lift (P.over i ≫ (nerve p).map f) (P.toCover i)
    (by rw [Category.assoc, map_base, (P.cart i).w])

@[reassoc (attr := simp)] theorem along_over (f : i ⟶ j) :
    P.along f ≫ P.over j = P.over i ≫ (nerve p).map f :=
  IsPullback.lift_fst ..

@[reassoc (attr := simp)] theorem along_toCover (f : i ⟶ j) :
    P.along f ≫ P.toCover j = P.toCover i :=
  IsPullback.lift_snd ..

@[simp] theorem along_id (i : SimplexCategoryᵒᵖ) : P.along (𝟙 i) = 𝟙 _ := by
  apply (P.cart i).hom_ext <;>
    simp only [along_over, along_toCover, (nerve p).map_id i, Category.id_comp, Category.comp_id]

@[simp] theorem along_comp (f : i ⟶ j) (g : j ⟶ k) :
    P.along (f ≫ g) = P.along f ≫ P.along g := by
  apply (P.cart k).hom_ext <;>
    simp only [along_over, along_toCover, Functor.map_comp, Category.assoc, along_over_assoc]

/-- The family of maps over the first Čech nerve is itself a simplicial diagram. -/
def arrows : SimplicialObject (Arrow C) where
  obj i := Arrow.mk (P.over i)
  map f := Arrow.homMk (P.along f) ((nerve p).map f) (P.along_over f)
  map_id i := Arrow.hom_ext _ _ (P.along_id i) ((nerve p).map_id i)
  map_comp f g := Arrow.hom_ext _ _ (P.along_comp f g) ((nerve p).map_comp f g)

/-- The map from each row cover to the original cover. -/
def toArrow (i : SimplexCategoryᵒᵖ) : P.arrows.obj i ⟶ Arrow.mk q :=
  Arrow.homMk (P.toCover i) (base p i) (P.cart i).w.symm

theorem arrows_map_toArrow (f : i ⟶ j) : P.arrows.map f ≫ P.toArrow j = P.toArrow i :=
  Arrow.hom_ext _ _ (P.along_toCover f) (map_base p f)

/-- In the second direction take the augmented Čech nerve of each row cover. -/
abbrev augmented : SimplicialObject (SimplicialObject.Augmented C) :=
  P.arrows ⋙ SimplicialObject.augmentedCechNerve

/-- The resulting bisimplicial object, forgetting the row augmentations. -/
abbrev diagram : SimplicialObject (SimplicialObject C) := P.augmented ⋙ drop

theorem point_eq : P.augmented ⋙ point = nerve p := rfl

theorem row_eq (i : SimplexCategoryᵒᵖ) :
    P.augmented.obj i = (Arrow.mk (P.over i)).augmentedCechNerve := rfl

/-- Projection to the power of the first cover. -/
abbrev fst (i j : SimplexCategoryᵒᵖ) :
    (P.diagram.obj i).obj j ⟶ (nerve p).obj i := base (P.over i) j

/-- Projection to the power of the second cover. -/
abbrev snd (i j : SimplexCategoryᵒᵖ) :
    (P.diagram.obj i).obj j ⟶ (nerve q).obj j := (changeBase (P.cart i)).app j

/-- Every bidegree is a fiber product of the two Čech powers. -/
theorem isPullback (i j : SimplexCategoryᵒᵖ) :
    IsPullback (P.fst i j) (P.snd i j) (base p i) (base q j) :=
  CechBaseChange.isPullback j (P.cart i)

@[reassoc] theorem outer_fst (f : i ⟶ j) (k : SimplexCategoryᵒᵖ) :
    (P.diagram.map f).app k ≫ P.fst j k = P.fst i k ≫ (nerve p).map f :=
  WidePullback.lift_base _ _ _ _

@[reassoc] theorem outer_snd (f : i ⟶ j) (k : SimplexCategoryᵒᵖ) :
    (P.diagram.map f).app k ≫ P.snd j k = P.snd i k := by
  have e := congrArg (SimplicialObject.cechNerve (C := C)).map (P.arrows_map_toArrow f)
  rw [Functor.map_comp] at e
  exact congr_app e k

@[reassoc] theorem inner_fst (k : SimplexCategoryᵒᵖ) (f : i ⟶ j) :
    (P.diagram.obj k).map f ≫ P.fst k j = P.fst k i :=
  map_base _ f

@[reassoc] theorem inner_snd (k : SimplexCategoryᵒᵖ) (f : i ⟶ j) :
    (P.diagram.obj k).map f ≫ P.snd k j = P.snd k i ≫ (nerve q).map f :=
  (changeBase (P.cart k)).naturality f

end Family

/-- Transposition at a single bidegree, determined by interchanging the two
projections of the pullback. -/
def swap (i j : SimplexCategoryᵒᵖ) : (P.diagram.obj i).obj j ≅ (Q.diagram.obj j).obj i :=
  (P.isPullback i j).flip.isoIsPullback _ _ (Q.isPullback j i)

@[reassoc] theorem swap_fst (i j : SimplexCategoryᵒᵖ) :
    (swap P Q i j).hom ≫ Q.fst j i = P.snd i j :=
  IsPullback.isoIsPullback_hom_fst ..

@[reassoc] theorem swap_snd (i j : SimplexCategoryᵒᵖ) :
    (swap P Q i j).hom ≫ Q.snd j i = P.fst i j :=
  IsPullback.isoIsPullback_hom_snd ..

theorem swap_outer {i i' : SimplexCategoryᵒᵖ} (f : i ⟶ i') (j : SimplexCategoryᵒᵖ) :
    (P.diagram.map f).app j ≫ (swap P Q i' j).hom =
      (swap P Q i j).hom ≫ (Q.diagram.obj j).map f := by
  apply (Q.isPullback j i').hom_ext
  · rw [Category.assoc, swap_fst, Family.outer_snd, Category.assoc, Family.inner_fst, swap_fst]
  · rw [Category.assoc, swap_snd, Family.outer_fst, Category.assoc, Family.inner_snd,
      swap_snd_assoc]

theorem swap_inner (i : SimplexCategoryᵒᵖ) {j j' : SimplexCategoryᵒᵖ} (g : j ⟶ j') :
    (P.diagram.obj i).map g ≫ (swap P Q i j').hom =
      (swap P Q i j).hom ≫ (Q.diagram.map g).app i := by
  apply (Q.isPullback j' i).hom_ext
  · rw [Category.assoc, swap_fst, Family.inner_snd, Category.assoc, Family.outer_fst,
      swap_fst_assoc]
  · rw [Category.assoc, swap_snd, Family.inner_fst, Category.assoc, Family.outer_snd, swap_snd]

/-- The natural comparison of the full bisimplicial diagrams. -/
def exchange : P.diagram.flip ≅ Q.diagram :=
  NatIso.ofComponents (fun j => NatIso.ofComponents (fun i => swap P Q i j)
    (fun f => swap_outer P Q f j)) (fun g => NatTrans.ext (funext fun i => swap_inner P Q i g))

theorem exchange_hom_app (i j : SimplexCategoryᵒᵖ) :
    ((exchange P Q).hom.app j).app i = (swap P Q i j).hom := rfl

theorem swap_inv (i j : SimplexCategoryᵒᵖ) : (swap P Q i j).inv = (swap Q P j i).hom := by
  apply (P.isPullback i j).hom_ext
  · rw [swap_fst, Iso.inv_comp_eq, swap_snd]
  · rw [swap_snd, Iso.inv_comp_eq, swap_fst]

/-- Reversing the two choices gives the inverse comparison. -/
theorem exchange_inverse :
    (flipFunctor _ _ _).map (exchange P Q).inv = (exchange Q P).hom :=
  NatTrans.ext (funext fun i => NatTrans.ext (funext fun j => swap_inv P Q i j))

end StackMHS.Descent.DoubleCech
