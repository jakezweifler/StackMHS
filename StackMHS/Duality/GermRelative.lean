module

public import StackMHS.Duality.GermSumBasic
public import StackMHS.Betti.Singular.ZoneCompare

/-!
# Relative singular cochains and germs vanishing on a subspace

For an embedded subspace D of X, distinguish the restriction to D
from the ambient germs along D. Both maps are degreewise surjective.
On Betti regular spaces their targets are quasi-isomorphic by the
comparison for ordinary zones. Therefore the inclusion of cochains
vanishing near D into the kernel of restriction is a quasi-isomorphism.
-/

@[expose] public noncomputable section

open Set Topology TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Betti

namespace StackMHS.Betti.GermSum

variable {D X : Type} [TopologicalSpace D] [TopologicalSpace X] {i : ℤ}

/-- Restriction to ambient germs along a subset. -/
abbrev alongSubset (S : Set X) : cochains X ⟶ₖ Zone.cx ℚ (Zone.ord S) :=
  Zone.relax (Zone.ord_le_ord (Set.subset_univ S))

/-- Germ cochains vanishing at every point of S. -/
abbrev vanishing (S : Set X) : (cochains X).Subcomplex := (alongSubset S).ker

theorem mem_vanishing (S : Set X) (c : (cochains X).E i) :
    c ∈ vanishing S i ↔ ∀ x ∈ S, (eval x).f i c = 0 := by
  change (alongSubset S).f i c = 0 ↔ _
  constructor
  · intro h x hx
    have he := Zone.at_relax (Zone.ord_le_ord (Set.subset_univ S)) hx c
    exact he.symm.trans ((congrArg _ h).trans (map_zero _))
  · intro h
    apply Zone.eq_zero_of_at
    intro x hx
    exact (Zone.at_relax _ hx c).trans (h x hx)

theorem mem_vanishing_iff (S : Set X) (c : (cochains X).E i) :
    c ∈ vanishing S i ↔ support c ⊆ Sᶜ := by
  rw [mem_vanishing]
  exact ⟨fun h x hx hs => hx (h x hs), fun h x hx =>
    (notMem_support c x).mp fun hc => h hc hx⟩

theorem alongSubset_surjective (S : Set X) (i : ℤ) :
    Function.Surjective ((alongSubset S).f i) :=
  Zone.relax_surj _ Set.Subset.rfl

/-- The ordinary relative zone realizes the vanishing subcomplex. -/
def zoneToVanishing (S : Set X) : Zone.cx ℚ (Zone.rel S) ⟶ₖ (vanishing S).cx :=
  (vanishing S).lift (Zone.relax (Zone.rel_le_one S)) (fun _ c =>
    (mem_vanishing _ _).mpr fun _ hx =>
      (Zone.at_relax (Zone.rel_le_one S) trivial c).trans (Zone.atPt_bd hx c))

@[simp] theorem zoneToVanishing_val (S : Set X) (c : (Zone.cx ℚ (Zone.rel S)).E i) :
    (vanishing S).val ((zoneToVanishing S).f i c) =
      (Zone.relax (Zone.rel_le_one S)).f i c := rfl

theorem zoneToVanishing_bijective (S : Set X) (i : ℤ) :
    Function.Bijective ((zoneToVanishing S).f i) := by
  constructor
  · intro a b h
    exact (Zone.shortExact (A := ℚ) (Zone.rel S)).inj i (congrArg (vanishing S).val h)
  · intro c
    obtain ⟨a,ha⟩ := ((Zone.shortExact (A := ℚ) (Zone.rel S)).exact i ((vanishing S).val c)).mp
      ((alongSubset S).f_val_ker c)
    exact ⟨a,(vanishing S).val_ext ha⟩

variable (f : C(D,X))

theorem pull_vanishing {S : Set X} {T : Set D} (h : Set.MapsTo f T S) :
    (pull f).MapsTo (vanishing S) (vanishing T) := by
  intro i c hc
  rw [mem_vanishing] at hc ⊢
  intro d hd
  rw [eval_pull, hc _ (h hd), map_zero]

theorem pull_surjective_of_injective (hf : Function.Injective f) (i : ℤ) :
    Function.Surjective ((pull f).f i) := by
  intro c
  obtain ⟨b,rfl⟩ := Zone.toAll_surj c
  obtain ⟨a,rfl⟩ := OAI.NumberTheory.Transcendence.Betti.pull_surjective f hf b
  exact ⟨(Zone.toAll ℚ X).f i a,rfl⟩

theorem pull_surjective (hf : IsClosedEmbedding f) (i : ℤ) :
    Function.Surjective ((pull f).f i) :=
  pull_surjective_of_injective f hf.injective i

theorem vanishing_le_ker : vanishing (Set.range f) ≤ (pull f).ker := by
  intro i c hc
  apply (Cx.Hom.mem_ker _ _).mpr
  apply ext
  intro x
  rw [eval_pull, (mem_vanishing _ c).mp hc (f x) (Set.mem_range_self _), map_zero, map_zero]

/-- Inclusion into the kernel of restriction to D. -/
abbrev toKernel : (vanishing (Set.range f)).cx ⟶ₖ (pull f).ker.cx :=
  Cx.Subcomplex.inclusion (vanishing_le_ker f)

/-- Read ambient germs on the subspace. -/
abbrev restrictAlong : Zone.cx ℚ (Zone.ord (Set.range f)) ⟶ₖ cochains D :=
  Zone.pullZ f (Zone.pre_to_one (r := Zone.ord (Set.range f)) fun d => Set.mem_range_self d)

@[simp] theorem restrictAlong_comp : (restrictAlong f).comp (alongSubset (Set.range f)) = pull f := by
  rw [restrictAlong, alongSubset, Zone.pullZ_relax]

theorem restrictAlong_surjective (hf : Function.Injective f) (i : ℤ) :
    Function.Surjective ((restrictAlong f).f i) := by
  intro c
  obtain ⟨a, rfl⟩ := pull_surjective_of_injective f hf i c
  exact ⟨(alongSubset (Set.range f)).f i a, congrArg (fun p => p.f i a) (restrictAlong_comp f)⟩

theorem restrictAlong_qiso (hf : IsEmbedding f) (hX : BettiRegular X)
    (hD : BettiRegular D) : (restrictAlong f).Qiso :=
  (Zone.Models.of_reg f hf rfl hX hD).qiso

theorem ker_restrictAlong_acyclic (hf : IsEmbedding f) (hX : BettiRegular X)
    (hD : BettiRegular D) : (restrictAlong f).ker.cx.Acyclic :=
  ((restrictAlong f).shortExact_ker (restrictAlong_surjective f hf.injective)).qiso_g_iff.mp
    (restrictAlong_qiso f hf hX hD)

theorem toKernel_qiso_of_embedding (hf : IsEmbedding f) (hX : BettiRegular X)
    (hD : BettiRegular D) : (toKernel f).Qiso := by
  have h := restrictAlong_qiso f hf hX hD
  exact (((alongSubset (Set.range f)).shortExact_ker (alongSubset_surjective _)).maps
    ((pull f).shortExact_ker (pull_surjective_of_injective f hf.injective))
    (toKernel f) (Cx.Hom.id _) (restrictAlong f) rfl (restrictAlong_comp f).symm).left
    Cx.Hom.qiso_id h

theorem toKernel_qiso (hf : IsClosedEmbedding f) (hX : BettiRegular X)
    (hD : BettiRegular D) : (toKernel f).Qiso :=
  toKernel_qiso_of_embedding f hf.isEmbedding hX hD

/-- The composite inclusion into the relative cone. -/
abbrev toRelative : (vanishing (Set.range f)).cx ⟶ₖ Zone.allRel ℚ f :=
  (pull f).toFiber.comp (toKernel f)

theorem toRelative_qiso (hf : IsClosedEmbedding f) (hX : BettiRegular X)
    (hD : BettiRegular D) : (toRelative f).Qiso :=
  ((pull f).qiso_toFiber (pull_surjective f hf)).comp (toKernel_qiso f hf hX hD)

end StackMHS.Betti.GermSum
