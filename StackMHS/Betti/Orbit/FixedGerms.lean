/-
Adapted from earlier local work in jakezweifler/moduli-of-curves.
Moduli/Nonvanishing/Betti/Descent/FixedGerms.lean,
Git blob 4e9d1022d051096fe55a2d0a7b399f086f7ce1fb.
-/
module

public import StackMHS.Duality.GermObjects
public import StackMHS.Duality.GermSliceOrdinary
public import StackMHS.Betti.Singular.ZoneLocal

/-!
# Stalks of invariant cochains on a proper étale groupoid

A germ of an invariant section is determined by its value at one
representative. A local primitive on the chart can be averaged over
the finite stabilizer, then extended as an invariant germ cochain.
-/

@[expose] public noncomputable section

open AlgebraicGeometry Stacks.Groupoids Set Topology Filter
open StackMHS.Descent.Groupoid StackMHS.Betti.OrbitSlice
open StackMHS.Betti.GermSum StackMHS.Betti.GermSum.Slice
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Betti (Zone)
open TopologicalSpace

namespace StackMHS.OrbitComparison

set_option maxHeartbeats 800000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false

variable {S : Scheme.{0}} (G : GroupoidScheme S)
    [IsSFT G.objects.hom] [IsSFT G.arrows.hom] (b : S.pt ℂ)

abbrev fixedCx := (objFixed G b).cx
abbrev forgetFixed := Sections.val (src G b) (tgt G b)

variable (x : space G b)

/-- Invariant germs at the orbit of x, inside the ordinary stalk at x. -/
abbrev germsAt := ((eval x).comp (forgetFixed G b)).range

def germMap : fixedCx G b ⟶ₖ (germsAt G b x).cx :=
  (germsAt G b x).lift _ (fun _ a => ⟨a,rfl⟩)

theorem germMap_surj (i : ℤ) : Function.Surjective ((germMap G b x).f i) := by
  intro z
  obtain ⟨a,ha⟩ := (germsAt G b x).val_mem z
  exact ⟨a,(germsAt G b x).val_ext ha⟩

theorem germMap_eq {i : ℤ} (a c : (fixedCx G b).E i) :
    (germMap G b x).f i a = (germMap G b x).f i c ↔
      (eval x).f i ((forgetFixed G b).f i a) = (eval x).f i ((forgetFixed G b).f i c) :=
  ⟨fun h => congrArg ((germsAt G b x).ι.f i) h, fun h => (germsAt G b x).val_ext h⟩

variable [Etale (source G).hom]

theorem germMap_same {i : ℤ} {a c : (fixedCx G b).E i}
    (h : (germMap G b x).f i a = (germMap G b x).f i c)
    (y : space G b) (he : orbit G b y = orbit G b x) :
    (germMap G b y).f i a = (germMap G b y).f i c := by
  have aux (z : space G b) : (germMap G b z).f i a = (germMap G b z).f i c ↔
      z ∉ support ((forgetFixed G b).f i (a-c)) := by
    rw [germMap_eq,notMem_support,map_sub,map_sub,sub_eq_zero]
  exact (aux y).mpr fun hy => (aux x).mp h
    (support_orbit ((objFixed G b).val_mem (a-c)) y x he hy)

variable [UniversallyClosed (endpoints G).hom]

/-- If a fixed cochain is exact near x as an ordinary germ, it already
has a fixed primitive near x. The averaging is on the finite slice only. -/
theorem primitive {i : ℤ} (a : (fixedCx G b).E i)
    (u : (cochains (space G b)).E (i-1))
    (hu : (eval x).f i ((cochains _).d (sub_add_cancel i 1) u) =
      (eval x).f i ((forgetFixed G b).f i a)) :
    ∃ v : (fixedCx G b).E (i-1), (germMap G b x).f i
      ((fixedCx G b).d (sub_add_cancel i 1) v) = (germMap G b x).f i a := by
  obtain ⟨A,hA⟩ := exists_schemeChart G b x (eventually_eval_eq hu)
  let V := A.domain
  let j := pull (incl V)
  let st : Stable A V := fun g y _ => (A.action g y).property
  let ρ := action A (Subset.refl V) st
  have he : (cochains V).d (sub_add_cancel i 1) (j.f _ u) =
      j.f i ((forgetFixed G b).f i a) := by
    rw [j.comm]
    apply StackMHS.Betti.GermSum.ext
    intro z
    rw [eval_pull,eval_pull]
    exact congrArg _ (hA z.property)
  let R := reynolds (ordinaryAction ρ)
  obtain ⟨v,hv⟩ := extend_fixed A (Subset.refl V) st (R.f _ (j.f _ u))
    (reynolds_fixed _ (ordinaryAction_mul ρ) _)
  have hd : j.f i ((forgetFixed G b).f i ((fixedCx G b).d (sub_add_cancel i 1) v)) =
      j.f i ((forgetFixed G b).f i a) := by
    rw [← (forgetFixed G b).comm, ← j.comm, show j.f _ ((forgetFixed G b).f _ v) = _ from hv,
      R.comm, he]
    exact reynolds_id _ (pull_fixed A (Subset.refl V) st ((objFixed G b).val_mem a))
  refine ⟨v,(germMap_eq G b x _ _).mpr ?_⟩
  rw [← sub_eq_zero, ← map_sub, ← notMem_support]
  intro hx
  have hx' : (⟨x,A.mem⟩ : V) ∈ support (j.f i
      ((forgetFixed G b).f i ((fixedCx G b).d (sub_add_cancel i 1) v) -
        (forgetFixed G b).f i a)) := by
    rw [support_pull_eq _ A.isOpen.isOpenEmbedding_subtypeVal.isLocalHomeomorph]
    exact hx
  rw [map_sub,hd,sub_self,support_zero] at hx'
  exact hx'

/-- Forgetting invariance on the stalk is injective on cohomology. -/
theorem germ_injective (i : ℤ) : Function.Injective ((germsAt G b x).ι.H i) := by
  rw [Cx.Hom.H_inj_iff]
  intro z _ hz
  obtain ⟨a,rfl⟩ := germMap_surj G b x i z
  obtain ⟨w,hw⟩ := hz.exists_d_eq (sub_add_cancel i 1)
  obtain ⟨u,rfl⟩ := eval_surjective x w
  obtain ⟨v,hv⟩ := primitive G b x a u (((eval x).comm _ u).symm.trans hw)
  exact (Cx.bdry_iff (sub_add_cancel i 1) _).mpr
    ⟨_,((germMap G b x).comm _ v).trans hv⟩

end StackMHS.OrbitComparison
