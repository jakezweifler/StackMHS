module

public import StackMHS.Duality.AtlasEtaleOpen
public import StackMHS.Hodge.FiniteTransfer

/-!
# Clopen degree loci for the source of an étale scheme groupoid

The images of a finite family of splitting covers are clopen. Group those
of equal size to cut out each analytic fiber cardinality by an algebraic
clopen. For a groupoid source, its degree is positive and constant along
arrows. The corresponding finite family of clopen immersions therefore
partitions the object scheme on complex points by invariant degree.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Stacks.Groupoids
open scoped Simplicial StackMHS.Betti

namespace StackMHS.Betti.FiniteTransfer

variable {S : Scheme.{0}} (s : S.pt ℂ) {E X : SFT S} (p : E ⟶ X)

/-- A frame enumerates the fiber at each point in its image. -/
theorem card_at_frame (T : Frame s p) (z : T.base.pt s) :
    Nat.card (fiber s p (T.g.pt z)) = T.size := by
  let f : Fin T.size → fiber s p (T.g.pt z) :=
    fun i => ⟨(T.u i).pt z, by rw [← SFT.pt_comp, T.over]⟩
  have hb : Function.Bijective f := by
    constructor
    · intro i j e
      exact (T.enumerates z _ (f i).property).unique rfl (congrArg Subtype.val e.symm)
    · intro y
      obtain ⟨i, hi, _⟩ := T.enumerates z _ y.property
      exact ⟨i, Subtype.ext hi⟩
  exact (Nat.card_congr (Equiv.ofBijective f hb).symm).trans (Nat.card_fin _)

variable [IsLocallyNoetherian S] [IsProper p.hom] [Etale p.hom]

/-- A clopen subscheme cutting out a prescribed degree on analytic fibers. -/
def degreeOpen (n : ℕ) : X.X.Opens :=
  ⟨⋃ a : {z // (frame s p z).size = n}, Set.range (frame s p a.val).g.hom,
    isOpen_iUnion fun a => (frame s p a.val).g.hom.isOpenMap.isOpen_range⟩

theorem degreeOpen_closed (n : ℕ) : IsClosed (degreeOpen s p n : Set X.X) :=
  isClosed_iUnion_of_finite fun a => (frame s p a.val).g.hom.isClosedMap.isClosed_range

theorem mem_degreeOpen (n : ℕ) (x : X.pt s) :
    x.val.support ∈ degreeOpen s p n ↔ Nat.card (fiber s p x) = n := by
  constructor
  · intro h
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp h
    obtain ⟨z, rfl⟩ := (mem_range_pt s (frame s p a.val).g x).mpr ha
    exact (card_at_frame s p (frame s p a.val) z).trans a.property
  · intro h
    obtain ⟨a, z, rfl⟩ := frame_covers s p x
    have he : (frame s p a).size = n := (card_at_frame s p (frame s p a) z).symm.trans h
    exact Set.mem_iUnion.mpr ⟨⟨a, he⟩, (mem_range_pt s (frame s p a).g _).mp ⟨z, rfl⟩⟩

abbrev degreeImm (n : ℕ) := X.openImm (degreeOpen s p n)

scoped instance degreeImm_closed (n : ℕ) : IsClosedImmersion (degreeImm s p n).hom := by
  refine IsClosedImmersion.of_isPreimmersion _ ?_
  rw [degreeImm, SFT.openImm_hom, Scheme.Opens.range_ι]
  exact degreeOpen_closed s p n

theorem card_degreeImm (n : ℕ) (x : X.pt s) :
    Nat.card (fiber s (degreeImm s p n) x) = if Nat.card (fiber s p x) = n then 1 else 0 := by
  have hr : x ∈ Set.range (degreeImm s p n).pt ↔ Nat.card (fiber s p x) = n := by
    rw [(degreeImm s p n).mem_range_analytic_pt, degreeImm, SFT.openImm_hom,
      Scheme.Opens.range_ι]
    exact mem_degreeOpen s p n x
  split
  next h =>
    obtain ⟨y, hy⟩ := hr.mpr h
    have : Unique (fiber s (degreeImm s p n) x) :=
      ⟨⟨⟨y, hy⟩⟩, fun z => Subtype.ext
        (((degreeImm s p n).isOpenEmbedding_pt s).injective (z.property.trans hy.symm))⟩
    exact Nat.card_unique
  next h =>
    have : IsEmpty (fiber s (degreeImm s p n) x) :=
      ⟨fun z => h (hr.mp ⟨z.val, z.property⟩)⟩
    exact Nat.card_of_isEmpty

/-- The finite set of values attained by the degrees of the splitting covers. -/
abbrev degreeIndex := Set.range (fun a => (frame s p a).size)

theorem sum_card_degreeImm [Fintype (degreeIndex s p)] (x : X.pt s) :
    ∑ i : degreeIndex s p, Nat.card (fiber s (degreeImm s p i.val) x) = 1 := by
  obtain ⟨a, z, rfl⟩ := frame_covers s p x
  let i : degreeIndex s p := ⟨(frame s p a).size, a, rfl⟩
  have hi : Nat.card (fiber s p ((frame s p a).g.an s z)) = i.val :=
    card_at_frame s p (frame s p a) z
  rw [Finset.sum_eq_single i]
  · rw [card_degreeImm, ite_eq_left hi]
  · intro b _ hb
    rw [card_degreeImm, ite_eq_right (fun h => hb (Subtype.ext (h.symm.trans hi)))]
  · simp

end StackMHS.Betti.FiniteTransfer

namespace StackMHS.Descent.Groupoid

open Betti Betti.FiniteTransfer

variable {S : Scheme.{0}} (G : GroupoidScheme S)
    [IsSFT G.objects.hom] [IsSFT G.arrows.hom] (s : S.pt ℂ)

private theorem fiber_card_square {B E X Y : SFT S} {f : B ⟶ E} {q : B ⟶ X}
    {p : E ⟶ Y} {g : X ⟶ Y} (sq : IsPullback f q p g) (z : X.pt s) :
    Nat.card (fiber s q z) = Nat.card (fiber s p (g.pt z)) :=
  Nat.card_congr (FiniteCover.fiberEquiv (f.an s) (g.an s) (SFT.an_comm s sq.w) (cart s sq) z)

/-- Composition with an arrow identifies source fibers at its two ends.
Both cardinalities equal that of the same fiber in degree two of the nerve. -/
theorem source_degree_invariant (z : (arrows G).pt s) :
    Nat.card (fiber s (source G) ((source G).pt z)) =
      Nat.card (fiber s (source G) ((target G).pt z)) := by
  let d (i : Fin 3) := (nerve G).δ i ≫ (arrowsIso G).hom
  have hs : IsPullback (d 1) (d 0) (source G) (source G) :=
    (face_square G (0 : Fin 2)).of_iso (Iso.refl _) (arrowsIso G) (arrowsIso G)
      (objectsIso G) (Category.id_comp _).symm (Category.id_comp _).symm
      (delta_source G) (delta_source G)
  have ht : IsPullback (d 2) (d 0) (source G) (target G) :=
    (face_square G (1 : Fin 2)).of_iso (Iso.refl _) (arrowsIso G) (arrowsIso G)
      (objectsIso G) (Category.id_comp _).symm (Category.id_comp _).symm
      (delta_source G) (delta_target G)
  exact (fiber_card_square s hs z).symm.trans (fiber_card_square s ht z)

theorem source_degree_pos [IsProper (source G).hom] [Etale (source G).hom]
    (x : (objects G).pt s) : 0 < Nat.card (fiber s (source G) x) := by
  have hid : identity G ≫ source G = 𝟙 _ := by
    change mapOver G.identity ≫ mapOver G.source = _
    rw [← mapOver_comp, G.source_identity, mapOver_id]
  have : Nonempty (fiber s (source G) x) :=
    ⟨⟨(identity G).pt x, by rw [← SFT.pt_comp, hid, SFT.pt_id]⟩⟩
  have : Finite (fiber s (source G) x) := finite_fiber s (source G) x
  exact Nat.card_pos

end StackMHS.Descent.Groupoid

namespace StackMHS.Boundary.NCAtlas

open Descent.Groupoid Betti.FiniteTransfer

variable {K : Type} [Field K] (A : NCAtlas (Sp K))
    [IsSFT A.groupoid.objects.hom] [IsSFT A.groupoid.arrows.hom]
    (s : (Sp K).pt ℂ) [IsProper (source A.groupoid).hom]

/-- A finite clopen partition by the positive degree of source. The
indicator of each piece is invariant under every arrow on analytic points. -/
theorem exists_source_partition :
    ∃ (ι : Type) (_ : Fintype ι) (X : ι → SchFT K) (f : ∀ i, X i ⟶ objects A.groupoid),
      (∀ i, IsProper (f i).hom) ∧ (∀ i, Etale (f i).hom) ∧
      (∀ x, (∑ i, Nat.card (fiber s (f i) x)) = 1) ∧
      ∃ n : ι → ℕ,
        (∀ i x, Nat.card (fiber s (source A.groupoid) ((f i).pt x)) = n i + 1) ∧
        ∀ i z, Nat.card (fiber s (f i) ((source A.groupoid).pt z)) =
          Nat.card (fiber s (f i) ((target A.groupoid).pt z)) := by
  let p := source A.groupoid
  let ι := degreeIndex s p
  have := Betti.finitePathComponents s (objects A.groupoid)
  let _ : Fintype ι := (Set.finite_range (fun a => (frame s p a).size)).fintype
  refine ⟨ι, inferInstance, fun i => (objects A.groupoid).openSub (degreeOpen s p i.val),
    fun i => degreeImm s p i.val, fun i => ?_, fun i => ?_, sum_card_degreeImm s p,
    fun i => i.val - 1, ?_, ?_⟩
  · exact inferInstanceAs (IsProper (degreeImm s p i.val).hom)
  · exact inferInstanceAs (Etale (degreeImm s p i.val).hom)
  · intro i x
    have h := ((degreeImm s p i.val).mem_range_analytic_pt _).mp (Set.mem_range_self x)
    rw [degreeImm, SFT.openImm_hom, Scheme.Opens.range_ι] at h
    have he := (mem_degreeOpen s p i.val _).mp h
    have hp := source_degree_pos A.groupoid s ((degreeImm s p i.val).pt x)
    change Nat.card (fiber s p ((degreeImm s p i.val).pt x)) = _
    change 0 < Nat.card (fiber s p ((degreeImm s p i.val).pt x)) at hp
    rw [he] at hp ⊢
    exact (Nat.sub_add_cancel hp).symm
  · intro i z
    rw [card_degreeImm, card_degreeImm, source_degree_invariant A.groupoid s z]

end StackMHS.Boundary.NCAtlas
