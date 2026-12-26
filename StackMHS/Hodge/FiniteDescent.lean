module

public import StackMHS.Hodge.SingularAction

/-!
# Descent to finite group invariants across an exact sequence

Consider an invariant map p : T → Y in any category. For a contravariant
mixed Hodge functor, descent means that pullback is injective with image
the invariant part. Averaging a preimage proves exactness on invariants,
so this property passes across five-term exact sequences. No freeness
hypothesis is needed for the group action in this algebraic argument.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite

namespace StackMHS

variable {C : Type*} [Category* C] {G : Type} [Group G]

/-- A group action and an invariant morphism. -/
structure OrbitMap (G : Type) [Group G] (C : Type*) [Category* C] where
  total : C
  base : C
  act : G →* End total
  p : total ⟶ base
  over : ∀ g, (act g).asHom ≫ p = p

namespace OrbitMap

variable (A : OrbitMap G C) (F : Cᵒᵖ ⥤ MHSCat.{0})

abbrev restriction : F.obj (op A.base) →ₗ[ℚ] F.obj (op A.total) :=
  (MHSCat.hom (F.map A.p.op)).toLinearMap

/-- Inverse pullback defines the left action on cohomology. -/
def action : Representation ℚ G (F.obj (op A.total)) where
  toFun g := (MHSCat.hom (F.map (A.act g⁻¹).asHom.op)).toLinearMap
  map_one' := by
    rw [inv_one, map_one, End.one_asHom, op_id, F.map_id]
    rfl
  map_mul' g h := by
    rw [mul_inv_rev, map_mul, End.mul_asHom, op_comp, F.map_comp]
    rfl

theorem invariant (x : F.obj (op A.base)) :
    A.restriction F x ∈ (A.action F).invariants := by
  intro g
  change MHSCat.hom (F.map A.p.op ≫ F.map (A.act g⁻¹).asHom.op) x =
    MHSCat.hom (F.map A.p.op) x
  rw [← F.map_comp, ← op_comp, A.over]

/-- The pullback identifies the source with all invariant classes. -/
structure Descends : Prop where
  inj : Function.Injective (A.restriction F)
  lift : ∀ x ∈ (A.action F).invariants, ∃ y, A.restriction F y = x

variable {F} {H : Cᵒᵖ ⥤ MHSCat.{0}} (f : F ⟶ H)

/-- The linear map underlying evaluation of a natural transformation. -/
abbrev atObj (X : C) : F.obj (op X) →ₗ[ℚ] H.obj (op X) :=
  (MHSCat.hom (f.app (op X))).toLinearMap

theorem natural (x : F.obj (op A.base)) :
    A.restriction H (atObj f A.base x) = atObj f A.total (A.restriction F x) :=
  congrArg (fun a => MHSCat.hom a x) (f.naturality A.p.op).symm

theorem equivariant (g : G) (x : F.obj (op A.total)) :
    A.action H g (atObj f A.total x) = atObj f A.total (A.action F g x) :=
  congrArg (fun a => MHSCat.hom a x) (f.naturality (A.act g⁻¹).asHom.op).symm

theorem map_mem {x : F.obj (op A.total)} (hx : x ∈ (A.action F).invariants) :
    atObj f A.total x ∈ (A.action H).invariants := by
  intro g
  rw [A.equivariant f g, hx g]

variable [Finite G]

/-- Averaging leaves the specified invariant image fixed. -/
theorem average_lift {y : H.obj (op A.total)} (hy : y ∈ (A.action H).invariants)
    (x : F.obj (op A.total)) (e : atObj f A.total x = y) :
    ∃ t ∈ (A.action F).invariants, atObj f A.total t = y := by
  let := Fintype.ofFinite G
  refine ⟨rationalAverage (A.action F) x, rationalAverage_mem _ _, ?_⟩
  calc
    _ = rationalAverage (A.action H) y := by
      rw [rationalAverage_apply, rationalAverage_apply, map_smul, map_sum]
      exact congrArg ((Fintype.card G : ℚ)⁻¹ • ·) (Finset.sum_congr rfl fun g _ =>
        (A.equivariant f g x).symm.trans (congrArg (A.action H g) e))
    _ = y := rationalAverage_fixed _ _ hy

section Comparison

variable {A}

omit [Finite G] in
theorem Descends.of_iso (h : A.Descends F) (e : F ≅ H) : A.Descends H where
  inj := by
    intro x y he
    have he' : atObj e.inv A.base x = atObj e.inv A.base y := by
      apply h.inj
      rw [A.natural, A.natural, he]
    exact ((MHSCat.isIso_iff_bijective _).mp (e.app (op A.base)).isIso_inv).1 he'
  lift x hx := by
    obtain ⟨z, hz⟩ := h.lift _ (A.map_mem e.inv hx)
    refine ⟨atObj e.hom A.base z, ?_⟩
    rw [A.natural, hz]
    change MHSCat.hom (e.inv.app (op A.total) ≫ e.hom.app (op A.total)) x = _
    rw [e.inv_hom_id_app]
    rfl

variable {F₁ F₂ F₃ F₄ F₅ : Cᵒᵖ ⥤ MHSCat.{0}}
    (a : F₁ ⟶ F₂) (b : F₂ ⟶ F₃) (c : F₃ ⟶ F₄) (d : F₄ ⟶ F₅)

/-- The five lemma for descent. The left and right chases use averaging
on the two preimages that need to be invariant. -/
theorem five (e₂ : ∀ X, Function.Exact (atObj a X) (atObj b X))
    (e₃ : ∀ X, Function.Exact (atObj b X) (atObj c X))
    (e₄ : ∀ X, Function.Exact (atObj c X) (atObj d X))
    (h₁ : A.Descends F₁) (h₂ : A.Descends F₂) (h₄ : A.Descends F₄)
    (h₅ : A.Descends F₅) : A.Descends F₃ where
  inj := by
    intro x y h
    have hxy : A.restriction F₃ (x - y) = 0 := by rw [map_sub, h, sub_self]
    have hc : atObj c A.base (x - y) = 0 := by
      apply h₄.inj
      rw [A.natural, hxy, map_zero, map_zero]
    obtain ⟨z, hz⟩ := (e₃ A.base _).mp hc
    have hb : atObj b A.total (A.restriction F₂ z) = 0 := by
      rw [← A.natural, hz, hxy]
    obtain ⟨t, ht⟩ := (e₂ A.total _).mp hb
    obtain ⟨t', hit, ht'⟩ := A.average_lift a (A.invariant F₂ z) t ht
    obtain ⟨v, hv⟩ := h₁.lift t' hit
    have hvz : atObj a A.base v = z := by
      apply h₂.inj
      rw [A.natural, hv, ht']
    apply sub_eq_zero.mp
    rw [← hz]
    exact (e₂ A.base z).mpr ⟨v, hvz⟩
  lift x hx := by
    obtain ⟨y, hy⟩ := h₄.lift _ (A.map_mem c hx)
    have hd : atObj d A.base y = 0 := by
      apply h₅.inj
      rw [A.natural, hy, map_zero]
      exact (e₄ A.total _).mpr ⟨x, rfl⟩
    obtain ⟨z, hz⟩ := (e₄ A.base y).mp hd
    have hc : atObj c A.total (x - A.restriction F₃ z) = 0 := by
      rw [map_sub, ← A.natural, hz, hy, sub_self]
    obtain ⟨t, ht⟩ := (e₃ A.total _).mp hc
    have hi := (A.action F₃).invariants.sub_mem hx (A.invariant F₃ z)
    obtain ⟨t', hit, ht'⟩ := A.average_lift b hi t ht
    obtain ⟨v, hv⟩ := h₂.lift t' hit
    refine ⟨atObj b A.base v + z, ?_⟩
    rw [map_add, A.natural, hv, ht', sub_add_cancel]

end Comparison

end OrbitMap
end StackMHS
