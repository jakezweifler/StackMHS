module

public import StackMHS.Duality.OpenPDTraceMaps
public import StackMHS.Geometry.Proj.Projective
public import StackMHS.Duality.OpenPDCovering
public import StackMHS.Betti.An.SFT
public import StackMHS.Duality.Poincare
public import StackMHS.Geometry.ProjectiveModel
public import StackMHS.Geometry.PD.Smooth
public import StackMHS.Betti.An.Etale

/-!
# Integration on an analytic open contained in an affine scheme chart

The ambient scheme need not be quasi-projective. Use the compactification
of an affine open only for its local calculation. The trace is independent
of that choice by normalization on point classes.
-/

@[expose] public noncomputable section

open Set Function Topology CategoryTheory AlgebraicGeometry
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.Betti

namespace StackMHS.Betti.GermSum

open Slice

variable {K : Type} [Field K] (X : SchFT K) (b : (Sp K).pt ℂ)

/-- An affine Zariski neighborhood of a subset of the analytic fiber. -/
structure AffineAround (V : Set (X.pt b)) where
  chart : SchFT K
  f : chart ⟶ X
  affine : IsAffine chart.X
  immersion : IsOpenImmersion f.hom
  cover : V ⊆ range (f.an b)

theorem exists_affineAround (x : X.pt b) :
    ∃ V : Set (X.pt b), IsOpen V ∧ x ∈ V ∧ Nonempty (AffineAround X b V) := by
  obtain ⟨i,y,hy⟩ := X.X.affineCover.exists_pt x.val
  let Z := X.X.affineCover.X i
  let g := X.X.affineCover.f i
  have : IsOpenImmersion g := inferInstanceAs (IsOpenImmersion (X.X.affineCover.f i))
  have : IsSFT (g ≫ X.π) := {}
  let L : SchFT K := ⟨Z,g ≫ X.π⟩
  let f : L ⟶ X := ⟨g,rfl⟩
  let z : L.pt b := ⟨y, by
    change (g ≫ X.π).pt y = _
    rw [Scheme.pt.pt_comp, show g.pt y = x.val from hy,x.property]⟩
  have : IsOpenImmersion f.hom := inferInstanceAs (IsOpenImmersion g)
  exact ⟨range (f.an b), (f.isOpenEmbedding_pt b).isOpen_range, ⟨z,Subtype.ext hy⟩,
    ⟨L,f,inferInstanceAs (IsAffine (X.X.affineCover.X i)),this,Subset.rfl⟩⟩

namespace AffineAround

variable {X b} {V W : Set (X.pt b)} (A : AffineAround X b V) (o : IsOpen V)
    {d : ℕ} (hd : ∀ x, X.π.rdim x = d)

def shrink (e : W ⊆ V) : AffineAround X b W :=
  ⟨A.chart,A.f,A.affine,A.immersion,e.trans A.cover⟩

theorem isOpenEmbedding : IsOpenEmbedding (A.f.an b) :=
  have := A.immersion
  A.f.isOpenEmbedding_pt b

def lift : C(V,A.chart.pt b) where
  toFun x := (A.cover x.property).choose
  continuous_toFun := by
    apply A.isOpenEmbedding.isEmbedding.continuous_iff.mpr
    have e : (A.f.an b) ∘ (fun x : V => (A.cover x.property).choose) = Subtype.val :=
      funext fun x => (A.cover x.property).choose_spec
    rw [e]
    exact continuous_subtypeVal

theorem lift_comp : (A.f.an b) ∘ A.lift = (Subtype.val : V → X.pt b) :=
  funext fun x => (A.cover x.property).choose_spec

include o in
theorem lift_open : IsOpenEmbedding A.lift :=
  A.isOpenEmbedding.of_comp _ (A.lift_comp.symm ▸ o.isOpenEmbedding_subtypeVal)

include o in
theorem lift_hol (x : V) : HolIsoAt A.lift x := by
  have := A.immersion
  have h : HolIsoAt (A.f.an b) (A.lift x) := A.f.hom.holIsoAt_an A.f.over _
  apply (h.postcomp_iff (f := A.lift) A.lift.continuous.continuousAt).mp
  rw [lift_comp]
  exact HolIsoAt.subtype_val (o.mem_nhds x.property)

def model : Compactification A.chart :=
  have := A.affine
  have : IsQuasiProjective A.chart.π := IsQuasiProjective.of_affine A.chart.π
  Classical.choice (Compactification.exists_of_quasiProjective A.chart)

variable [Smooth X.π]

include hd in
theorem compactPair : CompactPair (A.model.inclusion.an b) (A.model.j.an b) d :=
  have := A.immersion
  have := A.f.smooth_π
  (A.model.pdPair (d := d) (fun x => (A.f.rdim_π x).trans (hd _))).compactPair b

def trace (o : IsOpen V) (hd : ∀ x, X.π.rdim x = d) :
    Module.Dual ℚ ((compact V).H (2*d)) :=
  OpenPD.compactTrace (A.compactPair hd) A.lift (A.lift_open o)

theorem trace_bijective {i m : ℤ} (e : i+m=2*(d : ℤ)) :
    Bijective (((compactCup V).HLinear (OpenPD.compactCup_bilinear V) e).compr₂
      (A.trace o hd)) :=
  OpenPD.bijective_compactCup (A.compactPair hd) A.lift (A.lift_open o) e

theorem trace_eq (B : AffineAround X b V) : A.trace o hd = B.trace o hd :=
  OpenPD.compactTrace_eq (A.compactPair hd) A.lift (A.lift_open o)
    (B.compactPair hd) B.lift (B.lift_open o) (A.lift_hol o) (B.lift_hol o)

theorem trace_homeo (u : V ≃ₜ V) (hu : ∀ y, HolIsoAt u y) (z : (compact V).H (2*d)) :
    A.trace o hd ((compactPull u).H _ z) = A.trace o hd z :=
  OpenPD.compactTrace_homeo (A.compactPair hd) A.lift (A.lift_open o)
    (A.compactPair hd) A.lift (A.lift_open o) (A.lift_hol o) (A.lift_hol o) u hu z

variable {Y : SchFT K} [Smooth Y.π] {T : Set (Y.pt b)}
    (B : AffineAround Y b T) (p : IsOpen T) (he : ∀ y, Y.π.rdim y = d)

theorem trace_pull (u : C(V,T)) (hu : IsProperMap u) (au : ∀ y, HolIsoAt u y) {N : ℕ}
    (hn : ∀ z, Nat.card (u ⁻¹' {z}) = N) (z : (compact T).H (2*d)) :
    A.trace o hd ((OpenPD.compactProperPull u hu).H _ z) = (N : ℚ) * B.trace p he z :=
  OpenPD.compactTrace_pull (A.compactPair hd) A.lift (A.lift_open o)
    (B.compactPair he) B.lift (B.lift_open p) (A.lift_hol o) (B.lift_hol p) u hu au hn z

theorem trace_push [TopologicalSpace.MetrizableSpace T]
    (u : C(V,T)) (hu : IsOpenEmbedding u) (au : ∀ y, HolIsoAt u y) (z : (compact V).H (2*d)) :
    B.trace p he ((compactPush u hu.isLocalHomeomorph).H _ z) = A.trace o hd z :=
  OpenPD.compactTrace_push (A.compactPair hd) A.lift (A.lift_open o)
    (B.compactPair he) B.lift (B.lift_open p) (A.lift_hol o) (B.lift_hol p) u hu au z

end AffineAround
end StackMHS.Betti.GermSum
