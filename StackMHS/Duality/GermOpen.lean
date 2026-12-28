module

public import StackMHS.Duality.GermProjection

/-!
# Ordinary cohomology on an invariant open

Restriction realizes the quotient of ambient invariant cochains by
cochains zero on the open. Extend a representative degreewise and apply
the cutoff projection. Naturality guarantees the given restriction.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry Set Topology
open OAI.NumberTheory.Transcendence
open StackMHS.Descent StackMHS.Descent.SimplicialCell
open scoped Simplicial

namespace StackMHS.Betti.GermSum

open Sections

variable {S : Scheme.{0}} (s : S.pt ℂ) {X Y : SimplicialObject (SFT S)}
    (f : X ⟶ Y) {i : ℤ}

abbrev fixedRows (Y : SimplicialObject (SFT S)) := fixed (drop s Y 0) (tip s Y)
abbrev rows (Y : SimplicialObject (SFT S)) := invariantRows (diagram (SFT.anFunctor s)) (augment Y)

theorem mem_rows (X : SimplicialObject (SFT S)) (x : (cochains (level s X 0)).E i) :
    x ∈ rows s X i ↔ x ∈ fixedRows s X i :=
  (mem_invariantRows _ _ _).trans (mem_fixed _ _ x).symm

theorem face_naturality (j : Fin 2) (x : (cochains (level s Y 0)).E i) :
    (pull (face s X j)).f i ((pull (atLevel s f 0)).f i x) =
    (pull (atLevel s f 1)).f i ((pull (face s Y j)).f i x) := by
  rw [← pull_comp_apply, ← pull_comp_apply]
  exact congrArg (fun k => (pull k).f i x)
    (SFT.an_comm s (f.naturality (SimplexCategory.δ j).op))

def fixedRestriction : (fixedRows s Y).cx ⟶ₖ invariant s X :=
  (rows s X).lift ((pull (atLevel s f 0)).comp (fixedRows s Y).ι) (by
    intro i x
    apply (mem_rows s X _).mpr
    apply (mem_fixed _ _ _).mpr
    exact (face_naturality s f (0 : Fin 2) _).trans
      ((congrArg ((pull (atLevel s f 1)).f i) (val_fixed _ _ x)).trans
        (face_naturality s f (1 : Fin 2) _).symm))

abbrev openPart := range (atLevel s f 0)
abbrev ordinaryOn := ordinary (drop s Y 0) (tip s Y) (openPart s f)

def openRestriction : ordinaryOn s f ⟶ₖ invariant s X :=
  (supported (drop s Y 0) (tip s Y) (openPart s f)ᶜ).desc (fixedRestriction s f) (by
    intro i x hx
    apply (rows s X).val_ext
    rw [map_zero]
    change (pull (atLevel s f 0)).f i ((val (drop s Y 0) (tip s Y)).f i x) = 0
    apply GermSum.ext
    intro y
    rw [eval_pull, map_zero, (notMem_support _ _).mp (fun e =>
      (mem_supported _ _ _ _).mp hx e (mem_range_self y)), map_zero])

theorem openRestriction_read (x : (fixedRows s Y).cx.E i) :
    (rows s X).val ((openRestriction s f).f i ((read _ _ (openPart s f)).f i x)) =
      (pull (atLevel s f 0)).f i ((val (drop s Y 0) (tip s Y)).f i x) := rfl

variable {s f}

theorem openRestriction_injective (ho : IsOpenEmbedding (atLevel s f 0)) (i : ℤ) :
    Function.Injective ((openRestriction s f).f i) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x
  obtain ⟨y,rfl⟩ := read_surjective _ _ _ _ x
  intro hy
  refine (read_zero _ _ _ _).mpr ?_
  rintro _ ⟨a,rfl⟩
  have e := congrArg ((rows s X).val (i := i)) hy
  rw [openRestriction_read, map_zero] at e
  change (pull (atLevel s f 0)).f i ((val (drop s Y 0) (tip s Y)).f i y) = (0 : (cochains (level s X 0)).E i) at e
  apply (stalkPull_bijective _ ho.isLocalHomeomorph a).1
  rw [map_zero, ← eval_pull, e, map_zero]

theorem openRestriction_surjective {h : Faces Y} {c : (cochains (level s Y 0)).E 0}
    (hn : Normalized s h c) (hf : IsCartesian f) (hi : Function.Injective (atLevel s f 0))
    (i : ℤ) : Function.Surjective ((openRestriction s f).f i) := by
  intro x
  obtain ⟨a, ha⟩ := pull_surjective_of_injective _ hi i ((rows s X).val x)
  let b := (fixedRows s Y).sub _ (project_fixed hn a)
  refine ⟨(read _ _ _).f i b, (rows s X).val_ext ?_⟩
  rw [openRestriction_read]
  change (pull (atLevel s f 0)).f i (project hn i a) = _
  rw [project_naturality hf hn, ha]
  exact project_id _ ((mem_rows s X _).mp ((rows s X).val_mem x))

def openEquiv {h : Faces Y} {c : (cochains (level s Y 0)).E 0}
    (hn : Normalized s h c) (hf : IsCartesian f) (ho : IsOpenEmbedding (atLevel s f 0))
    (a : ℤ) : (ordinaryOn s f).H a ≃ₗ[ℚ] SimplicialBetti.HB s ℚ X a :=
  (LinearEquiv.ofBijective ((openRestriction s f).H a).toRatLinearMap
    (Cx.Hom.qiso_of_bijective _ (fun i => ⟨openRestriction_injective ho i,
      openRestriction_surjective hn hf ho.injective i⟩) a)).trans
    (nerveEquiv _ (hn.restrict hf) a)

end StackMHS.Betti.GermSum
