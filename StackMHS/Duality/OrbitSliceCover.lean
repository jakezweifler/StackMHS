module

public import StackMHS.Duality.OrbitSliceAction
public import StackMHS.Betti.FiniteTransferLifts
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Finite covering of a restricted groupoid

All arrows with both endpoints in a slice are parametrized by an
isotropy element and their source. This is a homeomorphism, so the
restricted source is proper. Its fibre has the order of the original
isotropy group everywhere on the slice, even where stabilizers shrink.
-/

@[expose] public noncomputable section

open Set Topology

namespace StackMHS.Betti.OrbitSlice.Chart

variable {X R Γ : Type*} [TopologicalSpace X] [TopologicalSpace R] [Group Γ]
  {s t : R → X} {x : X} {j : Γ → R} {m : Pairs s t → R} (A : Chart s t x j m)

/-- The arrows in the full restriction. -/
abbrev arrows := {r : R | s r ∈ A.domain ∧ t r ∈ A.domain}

theorem open_arrows (hs : Continuous s) (ht : Continuous t) : IsOpen A.arrows :=
  (A.isOpen.preimage hs).inter (A.isOpen.preimage ht)

/-- The restricted source map. -/
def src (hs : Continuous s) : C(A.arrows, A.domain) :=
  ⟨fun r => ⟨s r.val, r.property.1⟩,
    (hs.comp continuous_subtypeVal).subtype_mk (fun r => r.property.1)⟩

/-- The restricted target map. -/
def tgt (ht : Continuous t) : C(A.arrows, A.domain) :=
  ⟨fun r => ⟨t r.val, r.property.2⟩,
    (ht.comp continuous_subtypeVal).subtype_mk (fun r => r.property.2)⟩

theorem branch_mem (g : Γ) (y : A.domain) : A.branch g y ∈ A.arrows := by
  change s (A.branch g y) ∈ A.domain ∧ t (A.branch g y) ∈ A.domain
  rw [A.source, A.target]
  exact ⟨y.property, (A.action g y).property⟩

/-- The branch with label g, as a section of the restricted source. -/
def sheet (g : Γ) : C(A.domain, A.arrows) :=
  ⟨fun y => ⟨A.branch g y, A.branch_mem g y⟩,
    (A.branch g).continuous.subtype_mk (A.branch_mem g)⟩

@[simp] theorem src_sheet (hs : Continuous s) (g : Γ) (y : A.domain) :
    A.src hs (A.sheet g y) = y :=
  Subtype.ext (A.source g y)

@[simp] theorem tgt_sheet (ht : Continuous t) (g : Γ) (y : A.domain) :
    A.tgt ht (A.sheet g y) = A.action g y :=
  Subtype.ext (A.target g y)

/-- The label is determined by the disjoint ranges of the branches. -/
def label (r : A.arrows) : Γ :=
  (A.enumerate r.val r.property.1 r.property.2).exists.choose

theorem mem_label (r : A.arrows) : r.val ∈ range (A.branch (A.label r)) :=
  (A.enumerate r.val r.property.1 r.property.2).exists.choose_spec

theorem label_eq (r : A.arrows) (g : Γ) : A.label r = g ↔ r.val ∈ range (A.branch g) := by
  refine ⟨fun e => e ▸ A.mem_label r, ?_⟩
  intro hg
  exact (A.enumerate r.val r.property.1 r.property.2).unique (A.mem_label r) hg

@[simp] theorem label_sheet (g : Γ) (y : A.domain) : A.label (A.sheet g y) = g :=
  (A.label_eq _ _).mpr ⟨y, rfl⟩

@[simp] theorem sheet_src (hs : Continuous s) (r : A.arrows) :
    A.sheet (A.label r) (A.src hs r) = r := by
  obtain ⟨y, hy⟩ := A.mem_label r
  have e : A.sheet (A.label r) y = r := Subtype.ext hy
  have h : A.src hs r = y := (congrArg (A.src hs) e.symm).trans (A.src_sheet hs _ _)
  rw [h, e]

theorem continuous_label [TopologicalSpace Γ] : Continuous A.label := by
  apply continuous_def.mpr
  intro O _
  have e : A.label ⁻¹' O = ⋃ g ∈ O, (Subtype.val : A.arrows → R) ⁻¹' range (A.branch g) := by
    ext r
    constructor
    · intro h
      exact mem_iUnion.mpr ⟨_, mem_iUnion.mpr ⟨h, A.mem_label r⟩⟩
    · intro h
      obtain ⟨g, h⟩ := mem_iUnion.mp h
      obtain ⟨hg, hr⟩ := mem_iUnion.mp h
      change A.label r ∈ O
      rwa [(A.label_eq r g).mpr hr]
  rw [e]
  exact isOpen_iUnion fun g => isOpen_iUnion fun _ =>
    (A.open_range g).preimage continuous_subtypeVal

/-- Full parametrization, including the topology on the arrow space. -/
def arrowHomeo [TopologicalSpace Γ] [DiscreteTopology Γ] (hs : Continuous s) :
    A.arrows ≃ₜ Γ × A.domain where
  toFun r := (A.label r, A.src hs r)
  invFun p := A.sheet p.1 p.2
  left_inv r := A.sheet_src hs r
  right_inv _ := Prod.ext (A.label_sheet ..) (A.src_sheet ..)
  continuous_toFun := A.continuous_label.prodMk (A.src hs).continuous
  continuous_invFun := continuous_prod_of_discrete_left.mpr fun g => (A.sheet g).continuous

/-- Every source fibre, with its canonical labelling. -/
def fiberEquiv (hs : Continuous s) (y : A.domain) :
    {r : A.arrows // A.src hs r = y} ≃ Γ where
  toFun r := A.label r.val
  invFun g := ⟨A.sheet g y, A.src_sheet ..⟩
  left_inv r := Subtype.ext ((congrArg (A.sheet (A.label r.val)) r.property.symm).trans
    (A.sheet_src hs r.val))
  right_inv _ := A.label_sheet _ _

theorem card_fiber (hs : Continuous s) (y : A.domain) :
    Nat.card {r : A.arrows // A.src hs r = y} = Nat.card Γ :=
  Nat.card_congr (A.fiberEquiv hs y)

theorem proper_src [Finite Γ] (hs : Continuous s) : IsProperMap (A.src hs) := by
  let : TopologicalSpace Γ := ⊥
  let : DiscreteTopology Γ := ⟨rfl⟩
  exact isProperMap_snd_of_compactSpace.comp (A.arrowHomeo hs).isProperMap

theorem localHomeo_src (hs : IsLocalHomeomorph s) (ht : Continuous t) :
    IsLocalHomeomorph (A.src hs.continuous) := by
  apply IsLocalHomeomorph.of_comp _ A.isOpen.isOpenEmbedding_subtypeVal.isLocalHomeomorph
    (A.src _).continuous
  exact hs.comp (A.open_arrows hs.continuous ht).isOpenEmbedding_subtypeVal.isLocalHomeomorph

/-- The version needed by the existing rational transfer. -/
theorem finiteCover {X R Γ : Type} [TopologicalSpace X] [TopologicalSpace R] [T2Space R]
    [Group Γ] [Finite Γ] {s t : R → X} {x : X} {j : Γ → R} {m : Pairs s t → R}
    (A : Chart s t x j m) (hs : IsLocalHomeomorph s) (ht : Continuous t) :
    FiniteCover (A.src hs.continuous) :=
  FiniteCover.of_proper (A.proper_src _) (A.localHomeo_src hs ht)

end StackMHS.Betti.OrbitSlice.Chart
