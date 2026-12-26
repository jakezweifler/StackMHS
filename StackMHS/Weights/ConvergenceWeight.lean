module

public import StackMHS.Weights.ConvergenceCochain

/-!
# The filtration by images equals the weight filtration

For a finite filtration of a cochain complex in mixed Hodge structures, suppose the
p-th graded quotient has cohomology pure of weight q in degree p+q and zero below p.
Then W_q on Hⁿ is the image of the cohomology of the filtration step indexed by
the decreasing column n−q. This is an equality of rational subspaces.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows

universe u

namespace StackMHS.Weights

open MHSCat

namespace Abutment

variable {E : CohomologicalSpectralSequenceNat MHSCat.{u} 1} {n : ℕ} {H : MHSCat.{u}}
  (A : Abutment E n H) (h : PureRows E)

include h in
/-- All weights of this subobject are at most q. -/
theorem step_weight_top {q : ℕ} (hq : q ≤ n) :
    (A.filtration.obj (q + 1)).str.W q = ⊤ := by
  let S := A.filtration.obj (q + 1)
  obtain ⟨i, hi⟩ := S.str.topW
  rcases le_total i (q : ℤ) with hiq | hqi
  · exact top_unique (hi.ge.trans (S.str.monoW hiq))
  exact (weight_eq_of_grWeight_zero S hqi fun j hj _ =>
    A.isZero_before (grWeight j) (Nat.succ_le_succ hq) fun k hk =>
      (isPure_iff_grWeight_zero _ _).mp (stableTerm_isPure h n k) _ (by omega)).symm.trans hi

include h in
/-- The inclusion of each abutment step induces an isomorphism onto the intrinsic
weight substructure of the final object. -/
def stepWeightIso {q : ℕ} (hq : q ≤ n) :
    A.filtration.obj (q + 1) ≅ (weight q).obj H := by
  have : IsIso ((weightι q).app (A.filtration.obj (q + 1))) := by
    have : Epi ((weightι q).app (A.filtration.obj (q + 1))) :=
      (MHSCat.epi_iff_surjective _).mpr fun x =>
        ⟨⟨x, by rw [A.step_weight_top h hq]; exact Submodule.mem_top⟩, rfl⟩
    exact isIso_of_mono_of_epi _
  have := A.isIso_after (weight q) (Nat.succ_le_succ hq) fun j _ hj =>
    (isZero_weight_iff _ _).mpr ((stableTerm_isPure h n j).below q (by omega))
  exact (asIso ((weightι q).app (A.filtration.obj (q + 1)))).symm ≪≫
    asIso ((weight q).map (A.filtration.ι.app (q + 1)))

@[reassoc]
theorem stepWeightIso_hom_ι {q : ℕ} (hq : q ≤ n) :
    (A.stepWeightIso h hq).hom ≫ (weightι q).app H = A.filtration.ι.app (q + 1) := by
  dsimp only [stepWeightIso, Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv]
  rw [Category.assoc, (weightι q).naturality, IsIso.inv_hom_id_assoc]
  rfl

include h in
/-- Equality on the underlying rational subspaces, with no choice of splitting. -/
theorem weight_eq_range_ι {q : ℕ} (hq : q ≤ n) :
    H.str.W q = LinearMap.range (hom (A.filtration.ι.app (q + 1))).toLinearMap := by
  rw [← A.stepWeightIso_hom_ι h hq]
  ext x
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := (MHSCat.epi_iff_surjective (A.stepWeightIso h hq).hom).mp inferInstance ⟨x, hx⟩
    exact ⟨y, congrArg Subtype.val hy⟩
  · rintro ⟨y, rfl⟩
    exact ((hom (A.stepWeightIso h hq).hom).toLinearMap y).property

end Abutment

namespace CochainFiltration

open FiniteTower HomologicalComplex

variable {l : ℕ}

section Cochain

variable {C : Type*} [Category* C] [Abelian C]
  (A : FilteredObject (CochainComplex C ℤ) (Fin (l + 1)))

/-- Projection onto the quotient of step i by the bottom step. -/
abbrev lowerπ (i : Fin (l + 1)) :=
  cokernel.π (A.filtration.diagram.map (lower i))

theorem isIso_lowerπ (hb : IsZero (A.filtration.obj ⊥)) (i : Fin (l + 1)) :
    IsIso (lowerπ A i) :=
  cokernel.π_of_zero (hb.eq_of_src _ _)

variable (hb : IsZero (A.filtration.obj ⊥)) (ht : IsIso (A.filtration.ι.app ⊤))

@[reassoc]
theorem lowerπ_fullIso :
    lowerπ A ⊤ ≫ (fullIso A hb ht).hom = A.filtration.ι.app ⊤ := by
  have := isIso_lowerπ A hb ⊤
  change lowerπ A ⊤ ≫ inv (lowerπ A ⊤) ≫ A.filtration.ι.app ⊤ = _
  rw [IsIso.hom_inv_id_assoc]

/-- Inclusion of the interval starting at the bottom step into the full interval. -/
abbrev upperMap (i : Fin (l + 1)) :
    cokernel (A.filtration.diagram.map (lower i)) ⟶
    cokernel (A.filtration.diagram.map (lower ⊤)) :=
  (CochainTower.interval A.filtration.diagram).map
    (twoδ₂Toδ₁ (lower i) (upper i) (lower ⊤) rfl)

@[reassoc]
theorem lowerπ_upper (i : Fin (l + 1)) :
    lowerπ A i ≫ upperMap A i =
      A.filtration.diagram.map (upper i) ≫ lowerπ A ⊤ :=
  cokernel.π_desc ..

/-- Cohomology map from a step to its quotient by the bottom step. -/
abbrev lowerH (n : ℕ) (i : Fin (l + 1)) :
    (A.filtration.obj i).homology (n : ℤ) ⟶
      ((spectralObject A).H n).obj (mk₁ (lower i)) :=
  homologyMap (lowerπ A i) (n : ℤ)

include hb in
theorem isIso_lowerH (n : ℕ) (i : Fin (l + 1)) : IsIso (lowerH A n i) := by
  have := isIso_lowerπ A hb i
  exact inferInstanceAs (IsIso ((homologyFunctor C _ (n : ℤ)).map (lowerπ A i)))

/-- The quotient map from cohomology of the cutoff to the actual image
subobject used in the abutment filtration. -/
def toStep (n q : ℕ) :
    (A.filtration.obj (rowCut l n q)).homology (n : ℤ) ⟶ step (spectralObject A) n q :=
  lowerH A n (rowCut l n q) ≫
    (spectralObject A).pOpcycles (lower _) (upper _) n

include hb in
theorem epi_toStep (n q : ℕ) : Epi (toStep A n q) := by
  have := isIso_lowerH A hb n (rowCut l n q)
  unfold toStep
  infer_instance

@[reassoc]
theorem toStep_ι (hs : Supported A) (n q : ℕ) :
    toStep A n q ≫ (abutment A hs hb ht n).filtration.ι.app q =
      homologyMap (A.filtration.ι.app (rowCut l n q)) (n : ℤ) := by
  let i := rowCut l n q
  let F := homologyFunctor C (ComplexShape.up ℤ) (n : ℤ)
  change (lowerH A n i ≫ (spectralObject A).pOpcycles (lower i) (upper i) n) ≫
    (spectralObject A).fromOpcycles (lower i) (upper i) (lower ⊤) rfl n ≫
      (totalIso A hb ht n).hom = F.map (A.filtration.ι.app i)
  rw [Category.assoc, (spectralObject A).p_fromOpcycles_assoc]
  change F.map (lowerπ A i) ≫ F.map (upperMap A i) ≫ F.map (fullIso A hb ht).hom = _
  rw [← F.map_comp, ← F.map_comp, ← Category.assoc, lowerπ_upper, Category.assoc,
    lowerπ_fullIso, A.filtration.ι.naturality]
  exact congrArg (fun f => F.map f) (Category.comp_id (A.filtration.ι.app i))

include hb in
theorem isZero_step_cohomology (hs : Supported A) (p : ℤ) (n : ℕ) (hn : (n : ℤ) < p) :
    IsZero ((A.filtration.obj (cut l p)).homology (n : ℤ)) := by
  let := nonnegativeRows A hs
  have h : IsZero (((spectralObject A).H n).obj (mk₁ (lower (cut l p)))) := by
    rw [← Int.toNat_of_nonneg (show 0 ≤ p by omega)]
    exact isZero_tail _ _ _ (by omega)
  have := isIso_lowerH A hb n (cut l p)
  exact h.of_iso (asIso (lowerH A n (cut l p)))

end Cochain

section MixedHodge

private theorem range_comp_epi {X Y Z : MHSCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) [Epi f] :
    LinearMap.range (hom (f ≫ g)).toLinearMap = LinearMap.range (hom g).toLinearMap := by
  rw [hom_comp, MHS.Hom.comp_toLinearMap, LinearMap.range_comp,
    LinearMap.range_eq_top.mpr ((MHSCat.epi_iff_surjective f).mp inferInstance),
    Submodule.map_top]

variable (M : FilteredObject (CochainComplex MHSCat.{u} ℤ) (Fin (l + 1)))
  (hs : Supported M) (hb : IsZero (M.filtration.obj ⊥)) (ht : IsIso (M.filtration.ι.app ⊤))
  (hp : ∀ p q : ℕ, p < l → ((gr M p).homology ((p : ℤ) + q)).str.IsPure q)

include hs hb ht hp in
/-- The filtration on cohomology by images of filtration steps, with the shift by n,
is exactly the rational weight filtration in all integer weights. -/
theorem weight_eq_range (n : ℕ) (q : ℤ) :
    (M.X.homology (n : ℤ)).str.W q =
      LinearMap.range (hom (homologyMap (M.filtration.ι.app (cut l (n - q))) (n : ℤ))).toLinearMap := by
  let := nonnegativeRows M hs
  have h := FiniteTower.pureRows (spectralObject M) hp
  by_cases hq : q < 0
  · have hz := isZero_step_cohomology M hb hs (n - q) n (by omega)
    rw [(abutment M hs hb ht n).weight_zero_below h q hq,
      hz.eq_of_src (homologyMap (M.filtration.ι.app (cut l (n - q))) (n : ℤ)) 0, hom_zero,
      MHS.Hom.zero_toLinearMap, LinearMap.range_zero]
  by_cases hn : (n : ℤ) ≤ q
  · rw [(abutment M hs hb ht n).weight_top_above h q hn, cut_top l (by omega)]
    exact (LinearMap.range_eq_top.mpr ((MHSCat.epi_iff_surjective _).mp
      (inferInstanceAs (Epi ((homologyFunctor MHSCat _ (n : ℤ)).map
        (M.filtration.ι.app ⊤)))))).symm
  lift q to ℕ using (show 0 ≤ q by omega)
  have := epi_toStep M hb n (q + 1)
  have hc : cut l (n - (q : ℤ)) = rowCut l n (q + 1) := congrArg (cut l) (by omega)
  rw [hc, ← toStep_ι M hb ht hs]
  exact ((abutment M hs hb ht n).weight_eq_range_ι h (q := q) (by omega)).trans
    (range_comp_epi (toStep M n (q + 1))
      ((abutment M hs hb ht n).filtration.ι.app (q + 1))).symm

end MixedHodge

end CochainFiltration

end StackMHS.Weights
