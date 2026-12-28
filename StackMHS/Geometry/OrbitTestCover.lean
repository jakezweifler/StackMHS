module

public import StackMHS.Geometry.OrbitTestCoordinates
public import StackMHS.Geometry.OrbitTestProducts

/-!
# The finite cover of the projective model

Take the coproduct of the coordinate opens. On the inverse image of
the original tuple family, every summand maps étale to the object
scheme. The summand numbered zero dominates the object scheme.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.Groupoids

namespace StackMHS.Descent.Groupoid.OrbitTest.Model

local notation "s₀" => Sp.pt (RingHom.id ℂ)

variable {G : GroupoidScheme (Sp ℂ)} [IsSFT G.objects.hom] [IsSFT G.arrows.hom]
    {E : Listing G} (M : Model E)

/-- The open of Y corresponding to the given coordinate. -/
abbrev part (i : E.index) : SFT M.Y.X where
  X := M.openAt i
  π := (M.openAt i).ι
  sft := {}

instance (i : E.index) : IsOpenImmersion (M.part i).π :=
  inferInstanceAs (IsOpenImmersion (M.openAt i).ι)

/-- The coproduct of the opens. -/
abbrev V : SFT M.Y.X := ∐ M.part

abbrev inc (i : E.index) : M.part i ⟶ M.V := Sigma.ι M.part i

instance (i : E.index) : IsOpenImmersion (M.inc i).hom := SFTSum.inclusion_open M.part i

theorem cover_etale : Etale M.V.π := by
  have : IsZariskiLocalAtSource (@Etale.{0}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Etale)
  refine (SFTSum.locally_iff M.part (@Etale) _).mpr fun i => ?_
  rw [(M.inc i).over]
  infer_instance

/-- The covering projection. -/
def p : M.push M.V ⟶ M.Y := M.proj M.V

instance : Etale M.p.hom := M.cover_etale

instance [Etale (source G).hom] [CompactSpace (Orbit G s₀)] :
    Surjective M.p.hom := by
  constructor
  intro y
  obtain ⟨i, hy⟩ := M.covers y
  refine ⟨(M.inc i).hom ⟨y, hy⟩, ?_⟩
  change M.V.π ((M.inc i).hom _) = y
  exact congrArg (fun f : (M.part i).X ⟶ M.Y.X => f ⟨y, hy⟩) (M.inc i).over

def coord (i : E.index) : M.push (M.part i) ⟶ objects G :=
  lift M.P.j (M.proj (M.part i) ≫ M.f i) (by
    rintro _ ⟨x, rfl⟩
    exact x.property)

@[reassoc (attr := simp)]
theorem coord_fac (i : E.index) : M.coord i ≫ M.P.j = M.proj (M.part i) ≫ M.f i :=
  lift_fac ..

/-- The map to the original atlas. -/
def q : M.push M.V ⟶ objects G := assemble M.part (SFT.postFunctor M.Y.π) M.coord

@[reassoc (attr := simp)]
theorem inc_q (i : E.index) : (M.inc i).post M.Y.π ≫ M.q = M.coord i :=
  assemble_fac M.part (SFT.postFunctor M.Y.π) M.coord i

instance (i : E.index) : IsOpenImmersion (M.proj (M.part i)).hom :=
  inferInstanceAs (IsOpenImmersion (M.part i).π)

/-- The original tuple family lifts to each summand. -/
def liftPart (i : E.index) : E.T ⟶ M.push (M.part i) :=
  lift (M.proj (M.part i)) M.j (by
    rintro _ ⟨x, rfl⟩
    exact ⟨⟨M.j.hom x, M.mem_openAt i x⟩, rfl⟩)

@[reassoc (attr := simp)]
theorem liftPart_proj (i : E.index) :
    M.liftPart i ≫ M.proj (M.part i) = M.j := lift_fac ..

def liftV (i : E.index) : E.T ⟶ M.push M.V :=
  M.liftPart i ≫ (M.inc i).post M.Y.π

instance (i : E.index) : IsOpenImmersion (M.liftV i).hom := by
  have : IsOpenImmersion ((M.liftPart i).hom ≫ (M.part i).π) := by
    change IsOpenImmersion (M.liftPart i ≫ M.proj (M.part i)).hom
    rw [M.liftPart_proj]
    infer_instance
  have := IsOpenImmersion.of_comp (M.liftPart i).hom (M.part i).π
  exact inferInstanceAs (IsOpenImmersion ((M.liftPart i).hom ≫ (M.inc i).hom))

@[reassoc (attr := simp)]
theorem liftV_p (i : E.index) : M.liftV i ≫ M.p = M.j := by
  have h : (M.inc i).post M.Y.π ≫ M.p = M.proj (M.part i) := SFT.Hom.ext (M.inc i).over
  rw [liftV, Category.assoc, h, M.liftPart_proj]

@[reassoc (attr := simp)]
theorem liftV_q (i : E.index) : M.liftV i ≫ M.q = E.point i := by
  apply SFT.Hom.ext
  rw [← cancel_mono M.P.j.hom, ← SFT.comp_hom, ← SFT.comp_hom, liftV,
    Category.assoc (M.liftPart i), M.inc_q, Category.assoc, M.coord_fac,
    ← Category.assoc, M.liftPart_proj, M.on_f]

/-- The open over which the scheme test is étale. -/
abbrev good : M.Y.X.Opens := M.j.hom.opensRange

theorem dense_good : Dense (M.good : Set M.Y.X) := M.j.hom.denseRange

theorem liftV_surj (v : M.V.X) (hv : M.p.hom v ∈ M.good) :
    ∃ i : E.index, v ∈ Set.range (M.liftV i).hom := by
  obtain ⟨x, hx⟩ := hv
  obtain ⟨i, w, rfl⟩ := SFTSum.inclusion_cover M.part v
  refine ⟨i, x, ?_⟩
  change (M.inc i).hom ((M.liftPart i).hom x) = (M.inc i).hom w
  apply congrArg (M.inc i).hom
  apply (M.part i).π.isOpenEmbedding.injective
  change M.j.hom x = M.V.π ((M.inc i).hom w) at hx
  rw [← Scheme.Hom.comp_apply, (M.inc i).over] at hx
  rw [← Scheme.Hom.comp_apply]
  exact (congrArg (fun f => f.hom x) (M.liftPart_proj i)).trans hx

theorem etaleAt_q (v : M.V.X) (hv : M.p.hom v ∈ M.good) : M.q.hom.EtaleAt v := by
  obtain ⟨i, x, rfl⟩ := M.liftV_surj v hv
  apply Scheme.Hom.EtaleAt.of_open (f := (M.liftV i).hom)
  rw [← SFT.comp_hom, M.liftV_q]
  exact (E.point i).hom.etaleAt x

theorem etale_good : Etale ((M.p.hom ⁻¹ᵁ M.good).ι ≫ M.q.hom) :=
  Scheme.Hom.etale_iff_forall_etaleAt.mpr fun v =>
    ((M.p.hom ⁻¹ᵁ M.good).ι.etaleAt v).comp (M.etaleAt_q v.val v.property)

theorem dense_image : Dense (M.q.hom '' (M.p.hom ⁻¹' (M.good : Set M.Y.X))) := by
  refine Dense.mono ?_ (show Dense (Set.range (E.point 0).hom) from (E.point 0).hom.denseRange)
  rintro _ ⟨t, rfl⟩
  refine ⟨(M.liftV 0).hom t, ?_, ?_⟩
  · change M.p.hom _ ∈ Set.range M.j.hom
    rw [← Scheme.Hom.comp_apply, ← SFT.comp_hom, M.liftV_p]
    exact Set.mem_range_self _
  · rw [← Scheme.Hom.comp_apply, ← SFT.comp_hom, M.liftV_q]

end StackMHS.Descent.Groupoid.OrbitTest.Model
