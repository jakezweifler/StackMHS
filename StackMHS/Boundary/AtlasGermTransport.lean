module

public import StackMHS.Boundary.AtlasGermCup
public import StackMHS.Duality.GermObjects

/-!
# Ordinary and supported cohomology on the actual object space

The open is the analytic image of the interior chart. Its inverse image
under the canonical object homeomorphism of the nerve is the open used
for the relative comparison. Restriction along this homeomorphism
transports cup products before any use of a trace.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry Set Stacks.Groupoids
open OAI.NumberTheory.Transcendence
open StackMHS.Betti.GermSum StackMHS.Betti.GermSum.Slice StackMHS.Descent.Groupoid
open scoped Simplicial

namespace StackMHS.Betti.GermSum

section Change

variable {S : Scheme.{0}} (G : GroupoidScheme S)
    [IsSFT G.objects.hom] [IsSFT G.arrows.hom] (s : S.pt ℂ)
    {V : Set (space G s)} {U : Set (level s (nerve G) 0)}
    (h : objHomeo G s ⁻¹' V = U)

/-- Ordinary invariant cohomology transported along the object homeomorphism. -/
def levelOrdinaryEquiv (i : ℤ) :
    (Sections.ordinary (src G s) (tgt G s) V).H i ≃ₗ[ℚ]
      (Sections.ordinary (drop s (nerve G) 0) (tip s (nerve G)) U).H i := by
  subst U
  exact LinearEquiv.ofBijective ((toLevelOrdinary G s V).H i).toRatLinearMap
    (Cx.Hom.qiso_of_bijective _ (toLevelOrdinary_bijective G s V) i)

/-- Supported invariant cohomology transported along the object homeomorphism. -/
def levelSupportedEquiv (m : ℤ) :
    (Sections.compacts (src G s) (tgt G s) V).H m ≃ₗ[ℚ]
      (Sections.compacts (drop s (nerve G) 0) (tip s (nerve G)) U).H m := by
  subst U
  exact LinearEquiv.ofBijective ((toLevelSupported G s V).H m).toRatLinearMap
    (Cx.Hom.qiso_of_bijective _ (toLevelSupported_bijective G s V) m)

theorem levelEquiv_cup {i m n : ℤ} (e : i+m=n)
    (x : (Sections.ordinary (src G s) (tgt G s) V).H i)
    (y : (Sections.compacts (src G s) (tgt G s) V).H m) :
    (Sections.cup _ _ U).H e (levelOrdinaryEquiv G s h i x) (levelSupportedEquiv G s h m y) =
      levelSupportedEquiv G s h n ((Sections.cup _ _ V).H e x y) := by
  subst U
  exact (Cx.Pairing.Maps.H e (toLevel_cup G s V) x y).symm

end Change

theorem preimage_range_of_cartesian {S : Scheme.{0}} (s : S.pt ℂ)
    {X Y Z T : SFT S} {i : X ⟶ Y} {g : X ⟶ Z} {f : Y ⟶ T} {j : Z ⟶ T}
    (h : IsPullback i g f j) : f.an s ⁻¹' range (j.an s) = range (i.an s) := by
  ext y
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨x,⟨hx,_⟩,_⟩ := FiniteTransfer.cart s h z y hz.symm
    exact ⟨x,hx⟩
  · rintro ⟨x,rfl⟩
    exact ⟨g.an s x,DFunLike.congr_fun (SFT.an_comm s h.w).symm x⟩

end StackMHS.Betti.GermSum

namespace StackMHS.Boundary.NCAtlas

local notation "b" => Sp.pt (RingHom.id ℂ)

variable (A : NCAtlas (Sp ℂ)) [IsSFT A.groupoid.objects.hom] [IsSFT A.groupoid.arrows.hom]

/-- The complement of the closed divisor in the actual analytic object space. -/
def germOpen : Set (space A.groupoid b) := range ((mapOver A.interiorHom.mapObjects).an b)

theorem germOpen_compl :
    A.germOpen = (range (((objects A.groupoid).closedImm A.divisor).an b))ᶜ :=
  A.chart_truePair.range_an b

theorem isOpen_germOpen : IsOpen A.germOpen :=
  (A.chart_truePair.open_an b).isOpen_range

theorem preimage_germOpen :
    objHomeo A.groupoid b ⁻¹' A.germOpen = openPart b A.interiorImmersion := by
  have sq : IsPullback (A.interiorImmersion.app (op ⦋0⦌)) (objectsIso A.interior.groupoid).hom
      (objectsIso A.groupoid).hom (mapOver A.interiorHom.mapObjects) :=
    IsPullback.of_vert_isIso ⟨nerveMap_objects A.interiorHom⟩
  exact preimage_range_of_cartesian b sq

theorem saturated_germOpen :
    Sections.Saturated (src A.groupoid b) (tgt A.groupoid b) A.germOpen := by
  intro r
  obtain ⟨z,rfl⟩ := (arrHomeo A.groupoid b).surjective r
  change (target A.groupoid).pt (arrHomeo _ _ z) ∈ A.germOpen ↔
    (source A.groupoid).pt (arrHomeo _ _ z) ∈ A.germOpen
  rw [← objHomeo_tip, ← objHomeo_drop]
  change tip b A.ambient z ∈ objHomeo A.groupoid b ⁻¹' A.germOpen ↔
    drop b A.ambient 0 z ∈ objHomeo A.groupoid b ⁻¹' A.germOpen
  rw [A.preimage_germOpen]
  have hp (j : Fin 2) : face b A.ambient j ⁻¹' openPart b A.interiorImmersion =
      range (atLevel b A.interiorImmersion 1) :=
    preimage_range_of_cartesian b (A.interior_cartesian (SimplexCategory.δ j).op)
  exact Set.ext_iff.mp ((hp 1).trans (hp 0).symm) z

variable [UniversallyClosed (endpoints A.groupoid).hom] [CompactSpace (Orbit A.groupoid b)]

def objOrdinaryEquiv (i : ℤ) :
    (Sections.ordinary (src A.groupoid b) (tgt A.groupoid b) A.germOpen).H i ≃ₗ[ℚ] A.ordinary i :=
  (levelOrdinaryEquiv A.groupoid b A.preimage_germOpen i).trans (A.germOrdinaryEquiv i)

def objSupportedEquiv (m : ℤ) :
    (Sections.compacts (src A.groupoid b) (tgt A.groupoid b) A.germOpen).H m ≃ₗ[ℚ]
      A.stackRelative m :=
  (levelSupportedEquiv A.groupoid b A.preimage_germOpen m).trans (A.germSupportedEquiv m)

theorem objEquiv_cup {i m n : ℤ} (e : i+m=n)
    (x : (Sections.ordinary (src A.groupoid b) (tgt A.groupoid b) A.germOpen).H i)
    (y : (Sections.compacts (src A.groupoid b) (tgt A.groupoid b) A.germOpen).H m) :
    A.germCup e (A.objOrdinaryEquiv i x) (A.objSupportedEquiv m y) =
      A.objSupportedEquiv n ((Sections.cup (src A.groupoid b) (tgt A.groupoid b) A.germOpen).H e x y) := by
  unfold objOrdinaryEquiv objSupportedEquiv
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    A.germCup_apply]
  exact congrArg (A.germSupportedEquiv n)
    (levelEquiv_cup A.groupoid b A.preimage_germOpen e x y)

end StackMHS.Boundary.NCAtlas
