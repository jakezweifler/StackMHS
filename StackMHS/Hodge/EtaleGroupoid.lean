module

public import StackMHS.Hodge.GroupoidWeights
public import StackMHS.Weights.FiniteTransferGroupoid
public import StackMHS.Geometry.DenseGroupoid
public import StackMHS.Betti.DenseComponents
public import StackMHS.Geometry.OpenGroupoid

/-!
# Positive-degree weight zero for smooth étale groupoids

Restriction to an invariant open with finite source is an isomorphism on
the complex of functions on components. On that open, transfer embeds
cohomology in that of the smooth scheme of objects.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite Stacks.Groupoids
open StackMHS.Betti StackMHS.Descent.Groupoid StackMHS.Weights.SimplicialTower
open scoped Simplicial

namespace StackMHS

/-- A degreewise bijection on path components acts invertibly on the
whole alternating coface complex, before taking cohomology. -/
theorem Weights.SimplicialTower.isIso_componentPull_of_bijective_components
    {S : Scheme.{0}} (s : S.pt ℂ) {X Y : SimplicialObject (SFT S)} (f : X ⟶ Y)
    (h : ∀ p : ℕ, Function.Bijective (componentMap s (f.app (op ⦋p⦌)))) :
    IsIso (componentPull s f) := by
  have hi (p : ℕ) : IsIso ((componentPull s f).f p) := by
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    let e := Equiv.ofBijective _ (h p)
    change Function.Bijective (fun a : ZerothHomotopy ((Y _⦋p⦌).pt s) → ℚ => a ∘ e)
    exact (Equiv.arrowCongr e.symm (Equiv.refl ℚ)).bijective
  exact HomologicalComplex.Hom.isIso_of_components _

/-- A weight level embeds along a morphism which is monic at this level. -/
theorem MHSCat.weight_bot_of_weightMono {L N : MHSCat.{0}} (f : L ⟶ N) {m : ℤ}
    [Mono ((MHSCat.weight m).map f)] (h : N.str.W m = ⊥) : L.str.W m = ⊥ := by
  have hinj : Function.Injective ((MHSCat.hom f).weightMap m) :=
    (MHSCat.mono_iff_injective ((MHSCat.weight m).map f)).mp inferInstance
  apply eq_bot_iff.mpr
  intro x hx
  rw [Submodule.mem_bot]
  have hz : (⟨x, hx⟩ : L.str.W m) = 0 := by
    apply hinj
    rw [map_zero]
    have hm : (MHSCat.hom f) x ∈ N.str.W m := (MHSCat.hom f).mapW m ⟨x, hx, rfl⟩
    rw [h, Submodule.mem_bot] at hm
    exact Subtype.ext hm
  exact congrArg Subtype.val hz

namespace GroupoidBetti

variable {K : Type} [Field K] (s : K →+* ℂ)
    (G : GroupoidScheme (Sp K)) [IsSFT G.objects.hom] [IsSFT G.arrows.hom]

section Restriction

variable (V : G.objects.left.Opens) (hv : IsInvariantOpen G V)

private theorem open_qp (X : SchFT K) [IsQuasiProjective X.π] (W : X.X.Opens) :
    IsQuasiProjective (X.openSub W).π := by
  have : IsQuasiProjective W.ι := IsQuasiProjective.of_isImmersion _
  exact IsQuasiProjective.comp W.ι X.π

omit [IsSFT G.arrows.hom] in
theorem invariantObjects_smooth [Smooth (objects G).π] : Smooth (objects (restrictInvariantOpen G V hv)).π := by
  change Smooth (V.ι ≫ (objects G).π)
  infer_instance

omit [IsSFT G.arrows.hom] in
theorem invariantObjects_qp [IsQuasiProjective (objects G).π] :
    IsQuasiProjective (objects (restrictInvariantOpen G V hv)).π :=
  open_qp (objects G) V

omit [IsSFT G.objects.hom] in
theorem invariantArrows_qp [IsQuasiProjective (arrows G).π] :
    IsQuasiProjective (arrows (restrictInvariantOpen G V hv)).π :=
  open_qp (arrows G) (invariantArrows G V)

theorem invariantSource_etale [Etale (source G).hom] :
    Etale (source (restrictInvariantOpen G V hv)).hom := by
  exact MorphismProperty.of_isPullback (P := @Etale)
    (SFT.isPullback_hom (invariantSource_square G V hv)) inferInstance

end Restriction

variable [Smooth (objects G).π] [Etale (source G).hom]
    [IsQuasiProjective (objects G).π] [IsQuasiProjective (arrows G).π]

theorem weightZeroIso_of_components (V : G.objects.left.Opens) (hv : IsInvariantOpen G V) (n : ℕ)
    (hc : ∀ p : ℕ, Function.Bijective (componentMap (Sp.pt s)
      ((nerveMap (restrictInvariantOpenHom G V hv)).app (op ⦋p⦌)))) :
    IsIso ((MHSCat.weight 0).map (pull s n (restrictInvariantOpenHom G V hv))) := by
  have := invariantObjects_smooth G V hv
  have := invariantObjects_qp G V hv
  have := invariantArrows_qp G V hv
  have := invariantSource_etale G V hv
  apply (isIso_weightZero_iff s (restrictInvariantOpenHom G V hv) n).mpr
  have := isIso_componentPull_of_bijective_components _ _ hc
  infer_instance

omit [IsQuasiProjective (arrows G).π] in
/-- Finite étale transfer gives the vanishing as soon as the source is proper. -/
theorem weightZero_finiteEtale [IsProper (source G).hom] (n : ℕ) (hn : 0 < n) :
    (structureOnNerve s n G).W 0 = ⊥ := by
  have := finiteEtale_mono s G n
  exact MHSCat.weight_bot_of_weightMono (objectRestriction s G n)
    (scheme_smooth_lower s n (objects G) 0 (by omega))

omit [IsQuasiProjective (objects G).π] [IsQuasiProjective (arrows G).π] in
/-- An invariant dense open preserves the analytic components of every nerve term. -/
theorem invariantNerve_components (V : G.objects.left.Opens) (hv : IsInvariantOpen G V)
    (hd : Dense (V : Set G.objects.left)) (p : ℕ) :
    Function.Bijective (componentMap (Sp.pt s)
      ((nerveMap (restrictInvariantOpenHom G V hv)).app (op ⦋p⦌))) := by
  obtain ⟨ho, hp⟩ := invariantNerve_denseOpen G V hv hd p
  have := level_smooth G p
  exact componentMap_bijective_of_dense s _ hp

/-- Restriction to any invariant dense open is invertible at weight zero. -/
theorem weightZeroIso_of_dense (V : G.objects.left.Opens) (hv : IsInvariantOpen G V)
    (hd : Dense (V : Set G.objects.left)) (n : ℕ) :
    IsIso ((MHSCat.weight 0).map (pull s n (restrictInvariantOpenHom G V hv))) :=
  weightZeroIso_of_components s G V hv n (invariantNerve_components s G V hv hd)

/-- Weight zero vanishes in positive degree for the stable nerve of an
étale groupoid with smooth objects and quasi-projective objects and arrows. -/
theorem weightZero_vanishes (n : ℕ) (hn : 0 < n) :
    (structureOnNerve s n G).W 0 = ⊥ := by
  obtain ⟨V, hd, hV, hf⟩ := exists_dense_invariant_finite G
  have hv := (isInvariantOpen_iff_preimage_eq G V).mpr hV
  have hi := weightZeroIso_of_dense s G V hv hd n
  have := invariantObjects_smooth G V hv
  have := invariantObjects_qp G V hv
  have := invariantSource_etale G V hv
  have : IsFinite (source (restrictInvariantOpen G V hv)).hom := by
    rw [invariantSource_eq]
    exact hf
  exact MHSCat.weight_bot_of_weightMono (pull s n (restrictInvariantOpenHom G V hv))
    (weightZero_finiteEtale s (restrictInvariantOpen G V hv) n hn)

end GroupoidBetti
end StackMHS
