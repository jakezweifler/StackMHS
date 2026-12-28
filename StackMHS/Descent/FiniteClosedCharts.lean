module

public import StackMHS.Betti.Point.SFT
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import StacksFrontier.AlgebraicGeometry.Morphisms.Unramified.EtaleLocalStructure.DisjointDecomposition
import StackMHS.Geometry.Resolution.Disjoint

/-!
# Étale charts for finite unramified maps

Stacks 04HJ gives a splitting over an étale neighbourhood of each
point. For a quasi-compact target we can use one affine étale cover.
Over this cover and every scheme mapping into it, the source is covered
by open subschemes which are closed over the target. When the map is
separated these open pieces are clopen.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open OAI.NumberTheory.Transcendence.Resolution

namespace StackMHS.Descent

variable {Y Z U T V : Scheme.{0}}

/-- The domain is covered by open subschemes mapping by closed immersions. -/
def HasClosedPieces (p : Y ⟶ Z) : Prop :=
  ∀ y : Y, ∃ (A : Scheme.{0}) (j : A ⟶ Y),
    IsOpenImmersion j ∧ IsClosedImmersion (j ≫ p) ∧ y ∈ Set.range j

namespace HasClosedPieces

variable {p : Y ⟶ Z} {q : U ⟶ Z} {a : T ⟶ Y} {b : T ⟶ U}

/-- No compatibility of the chosen pieces with base change is required. -/
theorem baseChange (hp : HasClosedPieces p) (h : IsPullback a b p q) :
    HasClosedPieces b := by
  intro x
  obtain ⟨A, j, hj, hc, hx⟩ := hp (a x)
  refine ⟨_, pullback.snd j a, inferInstance, ?_, ?_⟩
  · exact MorphismProperty.of_isPullback (P := @IsClosedImmersion)
      ((IsPullback.of_hasPullback j a).paste_vert h) hc
  · rw [Scheme.Pullback.range_snd]
    exact hx

/-- A base change along a map factoring through a splitting chart inherits
closed pieces, including when the pullback itself is represented differently. -/
theorem along (hp : HasClosedPieces (pullback.snd p q))
    {a : T ⟶ Y} {b : T ⟶ V} {r : V ⟶ Z} (h : IsPullback a b p r)
    (g : V ⟶ U) (hg : g ≫ q = r) : HasClosedPieces b := by
  subst r
  let k := pullback.lift a (b ≫ g) (h.w.trans (Category.assoc b g q).symm)
  have hk : IsPullback (k ≫ pullback.fst p q) b p (g ≫ q) := by
    rw [show k ≫ pullback.fst p q = a from pullback.lift_fst ..]
    exact h
  exact hp.baseChange (hk.of_right (pullback.lift_snd ..) (IsPullback.of_hasPullback p q))

/-- Closed pieces over each summand give closed pieces over the disjoint union. -/
theorem of_sigma {ι : Type} {A : ι → Scheme.{0}} (u : ∀ i, A i ⟶ Z)
    (h : ∀ i, HasClosedPieces (pullback.snd p (u i))) :
    HasClosedPieces (pullback.snd p (Sigma.desc u)) := by
  let f := pullback.snd p (Sigma.desc u)
  intro x
  obtain ⟨i, hx⟩ := sigma_cover (X := A) (f x)
  let v := Sigma.ι A i
  have hsub := (IsPullback.of_hasPullback f v).paste_horiz
    (IsPullback.of_hasPullback p (Sigma.desc u))
  have hp := (h i).along hsub (𝟙 _) (by rw [Category.id_comp, show v ≫ Sigma.desc u = u i from
    Sigma.ι_comp_desc u i])
  obtain ⟨y, rfl⟩ : x ∈ Set.range (pullback.fst f v) := by
    rw [Scheme.Pullback.range_fst]
    exact hx
  obtain ⟨W, j, hj, hc, z, hz⟩ := hp y
  have : IsOpenImmersion v := sigma_open i
  have : IsClosedImmersion v := sigma_closed i
  refine ⟨W, j ≫ pullback.fst f v, inferInstance, ?_, z, ?_⟩
  · change IsClosedImmersion ((j ≫ pullback.fst f v) ≫ f)
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    infer_instance
  · rw [Scheme.Hom.comp_apply, hz]

/-- Shrink a Stacks 04HJ neighbourhood to an affine open containing the chosen point. -/
theorem exists_chart (p : Y ⟶ Z) [IsFinite p] [Unramified p] (z : Z) :
    ∃ (U : Scheme.{0}) (q : U ⟶ Z), IsAffine U ∧ Etale q ∧
      z ∈ Set.range q ∧ HasClosedPieces (pullback.snd p q) := by
  obtain ⟨W, n, V, hs, -, hc⟩ :=
    exists_etaleNeighborhood_disjoint_closed_decomposition_of_finite_unramified p z
  have hp : HasClosedPieces (pullback.snd p W.toBase) := by
    intro y
    rw [sSup_range] at hs
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp
      (show y ∈ iSup V from hs.symm ▸ (show y ∈ (⊤ : (pullback p W.toBase).Opens) by simp))
    exact ⟨_, (V i).ι, inferInstance, hc i, by rw [Scheme.Opens.range_ι]; exact hi⟩
  obtain ⟨i, x, hx⟩ := W.scheme.affineCover.exists_eq W.point
  let g := W.scheme.affineCover.f i
  refine ⟨_, g ≫ W.toBase, inferInstance, inferInstance, ⟨x, ?_⟩, ?_⟩
  · rw [Scheme.Hom.comp_apply, show g x = W.point from hx, W.map_point]
  · exact hp.along (IsPullback.of_hasPullback _ _) g rfl

/-- A single affine étale splitting chart over a quasi-compact target. -/
theorem exists_cover (p : Y ⟶ Z) [IsFinite p] [Unramified p] [CompactSpace Z] :
    ∃ (U : Scheme.{0}) (q : U ⟶ Z), IsAffine U ∧ Etale q ∧
      Surjective q ∧ HasClosedPieces (pullback.snd p q) := by
  classical
  choose W u ha he hm hc using exists_chart p
  have ho (z : Z) : IsOpen (Set.range (u z)) := (u z).isOpenMap.isOpen_range
  have h : Set.univ ⊆ ⋃ z, Set.range (u z) := fun z _ => Set.mem_iUnion.mpr ⟨z, hm z⟩
  obtain ⟨I, hi⟩ := isCompact_univ.elim_finite_subcover _ ho h
  let A := fun i : I => W i.val
  let f := fun i : I => u i.val
  have hall (i : I) : IsAffine (A i) := ha _
  refine ⟨∐ A, Sigma.desc f, inferInstance, ?_, ?_, of_sigma f (fun i => hc i.val)⟩
  · have : IsZariskiLocalAtSource (@Etale.{0}) :=
      HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Etale)
    exact IsZariskiLocalAtSource.sigmaDesc (fun i : I => he i.val)
  · constructor
    intro z
    obtain ⟨i, hI, x, hx⟩ := Set.mem_iUnion₂.mp (hi (Set.mem_univ z))
    refine ⟨(Sigma.ι A ⟨i, hI⟩) x, ?_⟩
    rw [← Scheme.Hom.comp_apply, Sigma.ι_comp_desc]
    exact hx

/-- The affine chart remains in the SFT category over an affine base. -/
theorem exists_sft_cover {S : Scheme.{0}} [IsAffine S] {Y Z : SFT S}
    (p : Y ⟶ Z) [IsFinite p.hom] [Unramified p.hom] :
    ∃ (U : SFT S) (q : U ⟶ Z), Etale q.hom ∧ Surjective q.hom ∧
      HasClosedPieces (pullback.snd p.hom q.hom) := by
  have : CompactSpace Z.X := QuasiCompact.compactSpace_of_compactSpace Z.π
  obtain ⟨A, f, ha, he, hs, hp⟩ := exists_cover p.hom
  have : IsSFT (f ≫ Z.π) := {}
  exact ⟨⟨A, f ≫ Z.π⟩, ⟨f, rfl⟩, he, hs, hp⟩

end HasClosedPieces

end StackMHS.Descent
