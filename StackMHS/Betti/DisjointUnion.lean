module

public import StackMHS.Geometry.QuasiProjectiveCoproduct
public import StackMHS.Betti.Singular.PullH
public import StackMHS.Betti.ClosedVanishing

/-!
# Singular cohomology of finite disjoint unions

A singular simplex is supported on a unique summand. Thus cochains
restrict bijectively to arbitrary families of cochains on the pieces,
and the same holds for singular cohomology with any coefficients.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Betti
open StackMHS.Boundary.ClosedCover

namespace StackMHS.SFTSum

variable {S : Scheme.{0}} {ι : Type} [Finite ι] (Y : ι → SFT S)
    (s : S.pt ℂ) {A : Type} [AddCommGroup A] {i : ℤ}

theorem unique_label {k l : ι} {x : (∐ Y).X} (hk : x ∈ Set.range (Sigma.ι Y k).hom)
    (hl : x ∈ Set.range (Sigma.ι Y l).hom) : k = l := by
  obtain ⟨a, rfl⟩ := hk
  obtain ⟨b, h⟩ := hl
  rw [inclusion_hom, inclusion_hom, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at h
  have e := (underlyingIso Y).hom.isOpenEmbedding.injective h
  exact congrArg Sigma.fst ((sigmaι_eq_iff _ _ _ _ _).mp e.symm)

theorem simplex_summand {n : ℕ} (t : C(simplex n, (∐ Y).pt s)) :
    ∃ k, ∀ x, (t x).val.support ∈ Set.range (Sigma.ι Y k).hom := by
  let a := ((∐ Y).π.anSupport s).comp t
  obtain ⟨k, hk⟩ := inclusion_cover Y (a (vertex 0))
  have := inclusion_open Y k
  have := inclusion_closed Y k
  have hc : IsClopen (Set.range (Sigma.ι Y k).hom) :=
    ⟨(Sigma.ι Y k).hom.isClosedEmbedding.isClosed_range,
      (Sigma.ι Y k).hom.isOpenEmbedding.isOpen_range⟩
  have ht := (hc.preimage a.continuous).eq_univ ⟨vertex 0, hk⟩
  exact ⟨k, fun x => ht.ge (Set.mem_univ x)⟩

theorem cochain_zero (x : (cochain A ((∐ Y).pt s)).E i)
    (h : ∀ k, (pull A ((Sigma.ι Y k).an s)).f i x = 0) : x = 0 := by
  cases i with
  | negSucc _ => exact Subsingleton.elim _ _
  | ofNat n =>
    refine Betti.eval_ext n rfl fun t => ?_
    obtain ⟨k, hk⟩ := simplex_summand Y s t
    have := inclusion_closed Y k
    exact (vanish_iff s _ n x).mp ((res_zero_iff _).mp (h k)) t hk

theorem cochain_ext {x y : (cochain A ((∐ Y).pt s)).E i}
    (h : ∀ k, (pull A ((Sigma.ι Y k).an s)).f i x = (pull A ((Sigma.ι Y k).an s)).f i y) :
    x = y := by
  apply sub_eq_zero.mp
  exact cochain_zero Y s _ (fun k => by rw [map_sub, h, sub_self])

theorem glue (x : ∀ k, (cochain A ((Y k).pt s)).E i) :
    ∃ y : (cochain A ((∐ Y).pt s)).E i, ∀ k, (pull A ((Sigma.ι Y k).an s)).f i y = x k := by
  classical
  let := Fintype.ofFinite ι
  have hc := inclusion_closed Y
  choose b hb hz using fun k => extend (s := s) (Sigma.ι Y k) (x k)
  refine ⟨∑ k, b k, fun k => ?_⟩
  rw [map_sum, Finset.sum_eq_single k]
  · exact hb k
  · intro l _ hl
    apply (res_zero_iff (Sigma.ι Y k)).mpr
    apply hz l
    cases i with
    | negSucc _ => exact Subsingleton.elim _ _
    | ofNat n =>
      rw [vanish_iff]
      intro t ht
      exact (hl (unique_label Y (x := (Sigma.ι Y l).hom (t (vertex 0)).val.support)
        ⟨_, rfl⟩ (ht (vertex 0)))).elim
  · simp

theorem cohomology_zero (x : cohom A ((∐ Y).pt s) i)
    (h : ∀ k, (pull A ((Sigma.ι Y k).an s)).H i x = 0) : x = 0 := by
  obtain ⟨a, ha, rfl⟩ := Cx.cl_surj x
  rw [Cx.cl_eq_zero ha]
  have hb (k : ι) := h k
  simp only [Cx.Hom.H_cl _ ha, Cx.cl_eq_zero (ha.map _)] at hb
  choose b eb using fun k => (hb k).exists_d_eq (sub_add_cancel i 1)
  obtain ⟨c, hc⟩ := glue Y s b
  refine ⟨c, cochain_ext Y s fun k => ?_⟩
  rw [← Cx.Hom.comm, hc, eb]

theorem cohomology_ext (R : Type) [Ring R] {x y : cohom R ((∐ Y).pt s) i}
    (h : ∀ k, pullH R ((Sigma.ι Y k).an s) i x = pullH R ((Sigma.ι Y k).an s) i y) :
    x = y := by
  apply sub_eq_zero.mp
  refine cohomology_zero Y s _ fun k => ?_
  rw [map_sub, sub_eq_zero]
  exact h k

/-- Cohomology of the union is the product of the cohomology groups. -/
def cohomologyEquiv (R : Type) [Ring R] (i : ℤ) :
    cohom R ((∐ Y).pt s) i ≃ₗ[R] ∀ k, cohom R ((Y k).pt s) i := by
  let f := LinearMap.pi (fun k => pullH R ((Sigma.ι Y k).an s) i)
  apply LinearEquiv.ofBijective f
  refine ⟨fun _ _ e => cohomology_ext Y s R (congrFun e), ?_⟩
  intro x
  choose a ha ea using fun k => Cx.cl_surj (x k)
  obtain ⟨b, hb⟩ := glue Y s a
  have hz : (cochain R ((∐ Y).pt s)).Cycle b := by
    apply cochain_zero Y s
    intro k
    rw [← Cx.Hom.comm, hb]
    exact ha k
  refine ⟨(cochain R ((∐ Y).pt s)).cl b, funext fun k => ?_⟩
  change (pull R ((Sigma.ι Y k).an s)).H i ((cochain R ((∐ Y).pt s)).cl b) = _
  rw [Cx.Hom.H_cl _ hz, hb, ea]

end StackMHS.SFTSum
