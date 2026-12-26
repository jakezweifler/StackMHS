module

public import StackMHS.Geometry.ActionStrings

/-!
# The first arrow and remaining string of a finite action

The Segal pullback over the source map is a product with the group
scheme. This gives coproduct coordinates recursively, with a change
of the initial point at each step.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.Groupoids
open CartesianMonoidalCategory Opposite
open scoped CategoryTheory.MonoidalCategory Simplicial

namespace StackMHS.FiniteAction

section General

variable {C : Type*} [Category* C] [CartesianMonoidalCategory C]
    {A B O R H U : C} (α : O ≅ U) (β : R ≅ H ⊗ U)
    {e : A ⟶ R} {t : A ⟶ B} {s : R ⟶ O} {c : B ⟶ O}
    (w : s ≫ α.hom = β.hom ≫ snd H U)
    (pb : IsPullback e t s c)

/-- A Segal square over a product projection reduces to a product. -/
def peelIso : A ≅ H ⊗ B where
  hom := lift (e ≫ β.hom ≫ fst H U) t
  inv := pb.lift
    (lift (fst H B) (snd H B ≫ c ≫ α.hom) ≫ β.inv)
    (snd H B) (by
      apply (cancel_mono α.hom).mp
      rw [Category.assoc, Category.assoc, w, Iso.inv_hom_id_assoc, lift_snd, Category.assoc])
  hom_inv_id := by
    apply pb.hom_ext
    · rw [Category.assoc, pb.lift_fst, Category.id_comp]
      apply (cancel_mono β.hom).mp
      rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, lift_fst, Category.assoc]
      · rw [Category.assoc, lift_snd, lift_snd_assoc, Category.assoc, ← w,
          ← Category.assoc, ← pb.w, Category.assoc]
    · rw [Category.assoc, pb.lift_snd, lift_snd, Category.id_comp]
  inv_hom_id := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, pb.lift_fst_assoc, Category.assoc,
        Iso.inv_hom_id_assoc, lift_fst, Category.id_comp]
    · rw [Category.assoc, lift_snd, pb.lift_snd, Category.id_comp]

end General

section ChangeIndex

variable {C : Type*} [Category* C] {J L : Type*} {X Y Z : C}

/-- Transport a coproduct decomposition under a bijection of indices,
an isomorphism on the sum and separate isomorphisms on the summands. -/
def changeIndex (f : J → (X ⟶ Y)) (g : L → (X ⟶ Z)) (E : J ≃ L)
    (u : J → (X ≅ X)) (p : Y ≅ Z) (h : ∀ j, f j ≫ p.hom = (u j).hom ≫ g (E j))
    (hg : IsColimit (Cofan.mk Z g)) : IsColimit (Cofan.mk Y f) := by
  refine Cofan.IsColimit.mk _ (fun s => p.hom ≫ Cofan.IsColimit.desc hg
    (fun l => (u (E.symm l)).inv ≫ s.inj (E.symm l))) ?_ ?_
  · intro s j
    rw [cofan_mk_inj, ← Category.assoc, h, Category.assoc]
    have H := Cofan.IsColimit.fac hg
      (fun l => (u (E.symm l)).inv ≫ s.inj (E.symm l)) (E j)
    simp only [cofan_mk_inj, E.symm_apply_apply] at H
    rw [H, Iso.hom_inv_id_assoc]
  · intro s m hm
    apply (cancel_epi p.inv).mp
    rw [Iso.inv_hom_id_assoc]
    apply Cofan.IsColimit.hom_ext hg
    intro l
    obtain ⟨j, rfl⟩ := E.surjective l
    rw [Cofan.IsColimit.fac, E.symm_apply_apply]
    apply (cancel_epi (u j).hom).mp
    rw [Iso.hom_inv_id_assoc, ← Category.assoc, cofan_mk_inj, ← h,
      Category.assoc, Iso.hom_inv_id_assoc]
    exact hm j

end ChangeIndex

open ActionNerve Descent.Groupoid.Segal

variable {G : Type} [Group G] {n : ℕ}

/-- The tail is expressed relative to its own initial vertex. -/
def tailLabel (v : Normalized G ⦋n+1⦌) : Normalized G ⦋n⦌ :=
  normalize (reindex (tail n) v.val)

/-- The arrow from the second vertex to the first has label v₁⁻¹. -/
def indexEquiv (G : Type) [Group G] (n : ℕ) :
    Normalized G ⦋n+1⦌ ≃ Σ _ : G, Normalized G ⦋n⦌ where
  toFun v := ⟨(v.val 1)⁻¹, tailLabel v⟩
  invFun u := ⟨Fin.cons 1 (fun j => u.snd.val j * u.fst⁻¹), Fin.cons_zero _ _⟩
  left_inv v := by
    apply Subtype.ext
    funext i
    cases i using Fin.cases with
    | zero => exact v.property.symm
    | succ j =>
      change Fin.cons (α := fun _ => G) 1 (fun k => (v.val k.succ * (v.val 1)⁻¹) *
        (v.val 1)⁻¹⁻¹) j.succ = v.val j.succ
      rw [Fin.cons_succ, inv_inv, inv_mul_cancel_right]
  right_inv := by
    rintro ⟨g, v⟩
    let t : Normalized G ⦋n+1⦌ :=
      ⟨Fin.cons 1 (fun j => v.val j * g⁻¹), Fin.cons_zero _ _⟩
    have ha : ∀ j : Fin (n+1), t.val j.succ = v.val j * g⁻¹ :=
      fun j => by simp [t]
    have hb : t.val 1 = g⁻¹ := (ha 0).trans (by rw [v.property, one_mul])
    have ht : tailLabel t = v := by
      apply Subtype.ext
      funext j
      change t.val j.succ * (t.val 1)⁻¹ = v.val j
      rw [ha, hb, inv_inv, inv_mul_cancel_right]
    change Sigma.mk (β := fun _ : G => Normalized G ⦋n⦌) (t.val 1)⁻¹ (tailLabel t) = _
    rw [hb, inv_inv, ht]

variable {S : Scheme.{0}} {X : SFT S} (a : G →* End X)

abbrev strings (n : ℕ) : Over S := (diagram a).simplicialScheme _⦋n⦌

/-- Split off the first edge using the source projection. -/
def peel (n : ℕ) : strings a (n+1) ≅ constantGroupSchemeObj G S ⊗ strings a n :=
  peelIso (H := constantGroupSchemeObj G S) (U := base X)
    (diagram a).objectsIso (diagram a).arrowsIso (by
      have he : last = SimplexCategory.δ (0 : Fin 2) := by ext i; fin_cases i; rfl
      rw [he]
      exact (diagram a).delta_one_zero)
    (Descent.Groupoid.segalOver (diagram a) n)

theorem simplex_zero (v : Normalized G ⦋0⦌) :
    simplex a v.val ≫ (diagram a).objectsIso.hom = 𝟙 (base X) := by
  rw [← (diagram a).pointEquiv_zero, point_simplex]
  change over (a (v.val 0)).asHom = 𝟙 _
  rw [v.property, map_one]
  rfl

theorem simplex_first (v : Normalized G ⦋n+1⦌) :
    simplex a v.val ≫ (diagram a).simplicialScheme.map (Descent.Groupoid.Segal.edge n).op ≫
      (diagram a).arrowsIso.hom =
    over (a (v.val 1)).asHom ≫ leg a (v.val 1)⁻¹ := by
  rw [← Category.assoc, simplex_reindex, ← (diagram a).pointEquiv_one, point_simplex]
  change over (a (v.val 1)).asHom ≫ leg a (v.val 0 * (v.val 1)⁻¹) = _
  rw [v.property, one_mul]

theorem simplex_tail (v : Normalized G ⦋n+1⦌) :
    simplex a v.val ≫ (diagram a).simplicialScheme.map (tail n).op =
      over (a (v.val 1)).asHom ≫ simplex a (tailLabel v).val :=
  (simplex_reindex a v.val (tail n)).trans
    (simplex_normalize a (reindex (tail n) v.val)).symm

omit [Group G] in
private theorem first_fst {A B C T : Over S} (f : A ⟶ B) (b : B ⟶ C)
    (r : C ⟶ constantGroupSchemeObj G S ⊗ base X) (u : A ⟶ base X)
    (y : base X ⟶ T) (h : G) (w : f ≫ b ≫ r = u ≫ constantGroupSchemeLeg (base X) h) :
    f ≫ b ≫ r ≫ fst _ _ =
      (u ≫ y ≫ constantGroupSchemeLeg T h) ≫ fst _ _ := by
  rw [← Category.assoc b, ← Category.assoc, w]
  simp

theorem simplex_peel (v : Normalized G ⦋n+1⦌) :
    simplex a v.val ≫ (peel a n).hom =
      over (a (v.val 1)).asHom ≫ simplex a (tailLabel v).val ≫
        constantGroupSchemeLeg (strings a n) (v.val 1)⁻¹ := by
  let H := constantGroupSchemeObj G S
  let d := (diagram a).simplicialScheme
  change simplex a v.val ≫ lift (d.map (Descent.Groupoid.Segal.edge n).op ≫
    (diagram a).arrowsIso.hom ≫ fst H (base X)) (d.map (tail n).op) = _
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, lift_fst]
    exact first_fst (simplex a v.val) (d.map (Descent.Groupoid.Segal.edge n).op)
      (diagram a).arrowsIso.hom (over (a (v.val 1)).asHom) (simplex a (tailLabel v).val)
      (v.val 1)⁻¹ (simplex_first a v)
  · rw [Category.assoc, lift_snd, Category.assoc, Category.assoc,
      constantGroupSchemeLeg_snd, Category.comp_id, simplex_tail]

/-- The normalized tuples exhibit the Stacks nerve as a finite
disjoint union in every degree. This calculation in the slice works
even before the finite-type hypotheses on the arrow scheme. -/
def simplexColimit (n : ℕ) : IsColimit (Cofan.mk (strings a n)
    (fun v : Normalized G ⦋n⦌ => simplex a v.val)) := by
  induction n with
  | zero =>
    let u : Normalized G ⦋0⦌ := ⟨fun _ => 1, rfl⟩
    have eq (v : Normalized G ⦋0⦌) : v = u := by
      apply Subtype.ext
      funext j
      have h : j = 0 := Subsingleton.elim (α := Fin 1) _ _
      rw [h]
      exact v.property
    let e : strings a 0 ≅ base X := (diagram a).objectsIso
    have he (v : Normalized G ⦋0⦌) : simplex a v.val ≫ e.hom = 𝟙 _ := simplex_zero a v
    refine Cofan.IsColimit.mk _ (fun t => e.hom ≫ t.inj u) ?_ ?_
    · intro t v
      rw [cofan_mk_inj, ← Category.assoc, he, Category.id_comp, eq v]
    · intro t m hm
      apply (cancel_epi e.inv).mp
      rw [Iso.inv_hom_id_assoc]
      have h : e.inv = simplex a u.val := by
        apply (cancel_mono e.hom).mp
        rw [Iso.inv_hom_id, he]
      rw [h]
      exact hm u
  | succ n ih =>
    let t := constantGroupSchemeTensorCofan (G := G) (strings a n)
    let F (i : Σ _ : G, Normalized G ⦋n⦌) :=
      simplex a i.snd.val ≫ constantGroupSchemeLeg (strings a n) i.fst
    have hf : IsColimit (Cofan.mk (constantGroupSchemeObj G S ⊗ strings a n) F) :=
      Cofan.isColimitTrans t (isColimit_constantGroupSchemeTensorCofan (G := G) (strings a n))
        (β := fun _ => Normalized G ⦋n⦌) (Y := fun _ _ => base X)
        (fun _ v => simplex a v.val) (fun _ => ih)
    exact changeIndex _ F (indexEquiv G n) (fun v => (action a (v.val 1)).asIso)
      (peel a n) (fun v => simplex_peel a v) hf

variable [Finite G]

/-- Canonical comparison in the slice, in a specified degree. -/
def levelIso (n : ℕ) :
    base (copies X (Normalized G ⦋n⦌)) ≅ strings a n :=
  cofanIso _ (simplexColimit a n)

end StackMHS.FiniteAction
