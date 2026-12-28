module

public import StackMHS.Geometry.OrbitTestModel
public import StackMHS.Geometry.Smooth.Reduced

/-!
# Extension of transition arrows on overlaps

Properness of the joint endpoints ensures extension across any locus
where both object coordinates are defined. Smoothness and density then
give the identities on morphisms.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.Groupoids

namespace StackMHS.Descent.Groupoid.OrbitTest

/-- Lift along an open immersion in SFT. -/
def lift {S : Scheme.{0}} {U P Z : SFT S} (j : U ⟶ P) [IsOpenImmersion j.hom]
    (f : Z ⟶ P) (h : Set.range f.hom ⊆ Set.range j.hom) : Z ⟶ U :=
  ⟨IsOpenImmersion.lift j.hom f.hom h, by
    rw [← j.over, IsOpenImmersion.lift_fac_assoc, f.over]⟩

@[reassoc (attr := simp)]
theorem lift_fac {S : Scheme.{0}} {U P Z : SFT S} (j : U ⟶ P) [IsOpenImmersion j.hom]
    (f : Z ⟶ P) (h) : lift j f h ≫ j = f := SFT.Hom.ext (IsOpenImmersion.lift_fac ..)

variable {G : GroupoidScheme (Sp ℂ)} [IsSFT G.objects.hom] [IsSFT G.arrows.hom]

namespace Model

variable {E : Listing G} (M : Model E)

/-- An étale scheme over the projective model viewed over the ground field. -/
abbrev push (Z : SFT M.Y.X) : SchFT ℂ := Z.post M.Y.π

def proj (Z : SFT M.Y.X) : M.push Z ⟶ M.Y := ⟨Z.π, rfl⟩

/-- The input of the graph resolution as an open of the resolved scheme. -/
abbrev orig : SFT M.Y.X := ⟨E.T.X, M.j.hom⟩

/-- Pull back the dense open to Z. -/
def importOpen (Z : SFT M.Y.X) : M.push (Z.prod M.orig) ⟶ M.push Z :=
  (SFT.fst Z M.orig).post M.Y.π

def localMap (Z : SFT M.Y.X) : M.push (Z.prod M.orig) ⟶ E.T :=
  ⟨(SFT.snd Z M.orig).hom, by
    rw [← M.j.over, ← Category.assoc]
    exact (SFT.snd Z M.orig).over_assoc M.Y.π⟩

theorem local_comm (Z : SFT M.Y.X) :
    M.importOpen Z ≫ M.proj Z = M.localMap Z ≫ M.j :=
  SFT.Hom.ext (SFT.prod_pb Z M.orig).w

variable (Z : SFT M.Y.X) [Etale Z.π]

instance : IsDominant (M.importOpen Z).hom := by
  refine ⟨Dense.mono ?_ (Dense.preimage
    (show Dense (Set.range M.j.hom) from M.j.hom.denseRange) Z.π.isOpenMap)⟩
  rintro x ⟨y, hy⟩
  obtain ⟨p, hp, _⟩ := Scheme.exists_preimage_of_isPullback (SFT.prod_pb Z M.orig) x y hy.symm
  exact ⟨p, hp⟩

theorem ext_dense {X : SchFT ℂ} {f g : M.push Z ⟶ X}
    (e : M.importOpen Z ≫ f = M.importOpen Z ≫ g) : f = g := by
  have : Smooth (M.push Z).π := inferInstanceAs (Smooth (Z.π ≫ M.Y.π))
  have := Smooth.isReduced (M.push Z).π
  exact SFT.Hom.ext (ext_of_isDominant_of_isSeparated X.π
    (f.over.trans g.over.symm) (M.importOpen Z).hom (congrArg SFT.Hom.hom e))

omit [Etale Z.π] in
theorem on_point (i : E.index) (a : M.push Z ⟶ objects G)
    (h : a ≫ M.P.j = M.proj Z ≫ M.f i) :
    M.importOpen Z ≫ a = M.localMap Z ≫ E.point i := by
  apply SFT.Hom.ext
  rw [← cancel_mono M.P.j.hom, ← SFT.comp_hom, ← SFT.comp_hom]
  rw [Category.assoc, h, ← Category.assoc, M.local_comm, Category.assoc, M.on_f, Category.assoc]

omit [Etale Z.π] in
theorem on_transition (i k : E.index) (a : M.push Z ⟶ arrows G)
    (h : a ≫ M.Q.j = M.proj Z ≫ M.r i k) :
    M.importOpen Z ≫ a = M.localMap Z ≫ E.transition i k := by
  apply SFT.Hom.ext
  rw [← cancel_mono M.Q.j.hom, ← SFT.comp_hom, ← SFT.comp_hom]
  rw [Category.assoc, h, ← Category.assoc, M.local_comm, Category.assoc, M.on_r, Category.assoc]

/-- On any étale overlap, if both object coordinates survive, the
transition coordinate lifts to the arrow scheme itself. -/
theorem extend_transition [IsProper (endpoints G).hom] (i k : E.index)
    (a b : M.push Z ⟶ objects G) (ha : a ≫ M.P.j = M.proj Z ≫ M.f i)
    (hb : b ≫ M.P.j = M.proj Z ≫ M.f k) :
    ∃ c : M.push Z ⟶ arrows G, c ≫ M.Q.j = M.proj Z ≫ M.r i k ∧
      c ≫ source G = a ∧ c ≫ target G = b := by
  let D := (objects G).prod (objects G)
  let w := SFT.pair (endpoints G) M.Q.j
  have hw : IsProper (w.hom ≫ (SFT.fst D M.Q.ambient).hom) := by
    rw [← SFT.comp_hom, SFT.pair_fst]
    infer_instance
  have : IsProper w.hom := IsProper.of_comp w.hom (SFT.fst D M.Q.ambient).hom
  let F := SFT.pair (SFT.pair a b) (M.proj Z ≫ M.r i k)
  have he : M.importOpen Z ≫ F = (M.localMap Z ≫ E.transition i k) ≫ w := by
    apply SFT.prod_ext
    · apply SFT.prod_ext
      · simp only [F, w, endpoints, Category.assoc, SFT.pair_fst,
          Listing.transition_source, M.on_point Z i a ha]
      · simp only [F, w, endpoints, Category.assoc, SFT.pair_fst,
          SFT.pair_snd, Listing.transition_target, M.on_point Z k b hb]
    · rw [Category.assoc, Category.assoc, SFT.pair_snd, SFT.pair_snd, ← Category.assoc,
        M.local_comm, Category.assoc, M.on_r, Category.assoc]
  have hF (x : Z.X) : F.hom x ∈ Set.range w.hom := by
    refine (M.importOpen Z).hom.denseRange.induction_on (p := fun z => F.hom z ∈ Set.range w.hom)
      x (w.hom.isClosedMap.isClosed_range.preimage F.hom.continuous) ?_
    intro t
    rw [← Scheme.Hom.comp_apply, ← SFT.comp_hom, he]
    exact Set.mem_range_self _
  have hr : Set.range (M.proj Z ≫ M.r i k).hom ⊆ Set.range M.Q.j.hom := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := hF x
    have e := congrArg (SFT.snd D M.Q.ambient).hom hy
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ← SFT.comp_hom, ← SFT.comp_hom,
      SFT.pair_snd, SFT.pair_snd] at e
    exact ⟨y, e⟩
  let c := lift M.Q.j (M.proj Z ≫ M.r i k) hr
  have hc := M.on_transition Z i k c (lift_fac ..)
  refine ⟨c, lift_fac .., M.ext_dense Z ?_, M.ext_dense Z ?_⟩
  · rw [← Category.assoc, hc, Category.assoc, E.transition_source, M.on_point Z i a ha]
  · rw [← Category.assoc, hc, Category.assoc, E.transition_target, M.on_point Z k b hb]

end Model

end StackMHS.Descent.Groupoid.OrbitTest
