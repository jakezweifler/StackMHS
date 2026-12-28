module

public import StackMHS.Descent.GroupoidNerve
public import StackMHS.Betti.An.SFT
public import StackMHS.Betti.An.Proper
public import StackMHS.Betti.An.Etale
public import StacksFrontier.AlgebraicGeometry.Groupoids.Stabilizer.Compose
public import StacksFrontier.AlgebraicGeometry.Groupoids.Slicing.GroupoidInverse

/-!
# Analytic orbit spaces of proper étale groupoids

Properness here is a condition on the joint map of the two endpoints.
The individual maps may have noncompact inverse images of compact sets.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Stacks.Groupoids Topology

namespace StackMHS.Descent.Groupoid

variable {S : Scheme.{0}} (G : GroupoidScheme S) [IsSFT G.objects.hom]
    [IsSFT G.arrows.hom] (s : S.pt ℂ)

/-- The joint map on objects and arrows. -/
abbrev endpoints : arrows G ⟶ (objects G).prod (objects G) :=
  SFT.pair (source G) (target G)

theorem isProperMap_endpoints [UniversallyClosed (endpoints G).hom] :
    IsProperMap (fun r : (arrows G).pt s => ((source G).pt r, (target G).pt r)) := by
  have h : IsProperMap ((endpoints G).pt : (arrows G).pt s → _) :=
    (endpoints G).hom.isProperMap_an (s := s) (endpoints G).over
  have h' := (SFT.prodPtHomeo (objects G) (objects G) s).isProperMap.comp h
  simpa only [Function.comp_def, SFT.prodPtHomeo_apply, endpoints, SFT.pair_pt,
    SFT.fst_pairPt, SFT.snd_pairPt] using h'

theorem target_etale_of_source [Etale (source G).hom] : Etale (target G).hom := by
  have hi := groupoidInverse_left_isIso G
  change Etale G.target.left
  rw [← G.source_inverse, Over.comp_left]
  exact inferInstanceAs (Etale (G.inverse.left ≫ (source G).hom))

theorem isLocalHomeomorph_source [Etale (source G).hom] :
    IsLocalHomeomorph ((source G).pt : (arrows G).pt s → _) :=
  (source G).hom.isLocalHomeomorph_an (s := s) (source G).over

theorem isLocalHomeomorph_target [Etale (source G).hom] :
    IsLocalHomeomorph ((target G).pt : (arrows G).pt s → _) :=
  have := target_etale_of_source G
  (target G).hom.isLocalHomeomorph_an (s := s) (target G).over

/-- Analytic points as generalized points of the given scheme over the base. -/
def ptOverEquiv (A : Over S) [IsSFT A.hom] :
    (ofOver A).pt s ≃ (Over.mk s.hom ⟶ A) where
  toFun x := Over.homMk x.val.hom (congrArg Scheme.pt.hom x.property)
  invFun f := ⟨⟨f.left⟩, Scheme.pt.ext (Over.w f)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The orbit equivalence relation on analytic points. -/
def orbitSetoid : Setoid ((objects G).pt s) where
  r x y := ∃ a : (arrows G).pt s, (source G).pt a = x ∧ (target G).pt a = y
  iseqv := by
    constructor
    · intro x
      refine ⟨(identity G).pt x, ?_, ?_⟩
      · change (mapOver G.source).pt ((mapOver G.identity).pt x) = _
        rw [← SFT.pt_comp, ← mapOver_comp, G.source_identity, mapOver_id, SFT.pt_id]
      · change (mapOver G.target).pt ((mapOver G.identity).pt x) = _
        rw [← SFT.pt_comp, ← mapOver_comp, G.target_identity, mapOver_id, SFT.pt_id]
    · rintro _ _ ⟨a, rfl, rfl⟩
      refine ⟨(mapOver G.inverse).pt a, ?_, ?_⟩
      · change (mapOver G.source).pt _ = (mapOver G.target).pt _
        rw [← SFT.pt_comp, ← mapOver_comp, G.source_inverse]
      · change (mapOver G.target).pt _ = (mapOver G.source).pt _
        rw [← SFT.pt_comp, ← mapOver_comp, G.target_inverse]
    · rintro _ _ _ ⟨a, rfl, rfl⟩ ⟨b, h, rfl⟩
      let f := ptOverEquiv s G.arrows b
      let g := ptOverEquiv s G.arrows a
      have he : f ≫ G.source = g ≫ G.target :=
        congrArg (ptOverEquiv s G.objects) h
      refine ⟨(ptOverEquiv s G.arrows).symm (G.compose f g he), ?_, ?_⟩
      · exact (ptOverEquiv s G.objects).injective (groupoidCompose_source G f g he)
      · exact (ptOverEquiv s G.objects).injective (groupoidCompose_target G f g he)

/-- Orbit space of the analytic groupoid, with its quotient topology. -/
abbrev Orbit := Quotient (orbitSetoid G s)

/-- Projection from the analytic chart to the space of orbits. -/
def orbit : (objects G).pt s → Orbit G s := Quotient.mk _

theorem orbit_eq_iff {x y : (objects G).pt s} :
    orbit G s x = orbit G s y ↔
      ∃ a : (arrows G).pt s, (source G).pt a = x ∧ (target G).pt a = y :=
  Quotient.eq

theorem orbit_source (a : (arrows G).pt s) :
    orbit G s ((source G).pt a) = orbit G s ((target G).pt a) :=
  (orbit_eq_iff G s).mpr ⟨a, rfl, rfl⟩

theorem isQuotientMap_orbit : IsQuotientMap (orbit G s) :=
  isQuotientMap_quotient_mk'

theorem preimage_orbit_image (V : Set ((objects G).pt s)) :
    orbit G s ⁻¹' (orbit G s '' V) = (target G).pt '' ((source G).pt ⁻¹' V) := by
  ext y
  constructor
  · rintro ⟨x, hx, he⟩
    obtain ⟨a, rfl, rfl⟩ := (orbit_eq_iff G s).mp he
    exact ⟨a, hx, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨_, ha, orbit_source G s a⟩

theorem isOpenQuotientMap_orbit [Etale (source G).hom] :
    IsOpenQuotientMap (orbit G s) := by
  have h := isQuotientMap_orbit G s
  refine ⟨h.surjective, h.continuous, fun V hV => h.isOpen_preimage.mp ?_⟩
  rw [preimage_orbit_image]
  exact (isLocalHomeomorph_target G s).isOpenMap _ (hV.preimage ((source G).continuous_pt s))

theorem t2Space_orbit [Etale (source G).hom] [UniversallyClosed (endpoints G).hom] :
    T2Space (Orbit G s) := by
  apply (t2Space_iff_of_isOpenQuotientMap (isOpenQuotientMap_orbit G s)).mpr
  convert (isProperMap_endpoints G s).isClosed_range using 1
  ext p
  simp only [Set.mem_ofPred_eq, orbit_eq_iff, Set.mem_range,
    Prod.ext_iff]

/-- A compact set in the chart whose interior meets every orbit. -/
theorem exists_compact_orbit_cover [Etale (source G).hom]
    [WeaklyLocallyCompactSpace ((objects G).pt s)] [CompactSpace (Orbit G s)] :
    ∃ L : Set ((objects G).pt s), IsCompact L ∧
      ∀ x : (objects G).pt s, ∃ a : (arrows G).pt s,
        (source G).pt a = x ∧ (target G).pt a ∈ interior L := by
  choose K hc hk using fun x : (objects G).pt s => exists_compact_mem_nhds x
  let W (x : (objects G).pt s) := orbit G s '' interior (K x)
  have ho := isOpenQuotientMap_orbit G s
  have h : Set.univ ⊆ ⋃ x, W x := by
    rintro q _
    obtain ⟨x, rfl⟩ := ho.surjective q
    exact Set.mem_iUnion.mpr ⟨x, x, mem_interior_iff_mem_nhds.mpr (hk x), rfl⟩
  obtain ⟨I, hI⟩ := isCompact_univ.elim_finite_subcover W
    (fun x => ho.isOpenMap _ isOpen_interior) h
  refine ⟨⋃ x ∈ I, K x, I.isCompact_biUnion fun i _ => hc i, fun x => ?_⟩
  obtain ⟨i, hi, y, hy, e⟩ := Set.mem_iUnion₂.mp (hI (Set.mem_univ (orbit G s x)))
  obtain ⟨a, rfl, rfl⟩ := (orbit_eq_iff G s).mp e.symm
  exact ⟨a, rfl, interior_mono (Set.subset_iUnion₂ (s := fun j _ => K j) i hi) hy⟩

end StackMHS.Descent.Groupoid
