module

public import StackMHS.Duality.GermDuality

/-!
# Gluing traces on a finite cover

On an intersection, vanishing in the single degree just above the trace
degree makes the sum of the two extension maps surjective. Exactness at
the middle term identifies the ambiguity with a class on the intersection.
Consequently compatible local functionals give a unique global trace.
-/

@[expose] public noncomputable section

open Set Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Cx

namespace StackMHS.Betti.GermSum.Sections

variable {X R : Type} [TopologicalSpace X] [TopologicalSpace R] {s t : C(R,X)}
    {V W U : Set X} {n : ℤ}

abbrev top (s t : C(R,X)) (V : Set X) (n : ℤ) := (compacts s t V).H n

def send (s t : C(R,X)) (n : ℤ) (v : V ⊆ W) : top s t V n →ₗ[ℚ] top s t W n :=
  ((extend s t v).H n).toRatLinearMap

theorem send_send (v : V ⊆ W) (w : W ⊆ U) (x : top s t V n) :
    send s t n w (send s t n v x) = send s t n (v.trans w) x := by
  change (((extend s t w).H n).comp ((extend s t v).H n)) x = _
  rw [← Hom.comp_H]
  rfl

theorem send_refl (v : V ⊆ V) (x : top s t V n) : send s t n v x = x := by
  change (Hom.id (compacts s t V)).H n x = x
  rw [Hom.id_H]
  rfl

theorem decompose (hs : Splits s t V W)
    (hi : Subsingleton (top s t (V ∩ W) (n+1))) (z : top s t (V ∪ W) n) :
    ∃ x : top s t V n, ∃ y : top s t W n,
      send s t n subset_union_left x - send s t n subset_union_right y = z :=
  ((IsCart.of_shortExact (compact_shortExact hs)).right_exact rfl z).mp (hi.elim ..)

theorem decompose_eq (hs : Splits s t V W)
    (hi : Subsingleton (top s t (V ∩ W) (n+1))) (eq : V ∪ W = U)
    (v : V ⊆ U) (w : W ⊆ U) (z : top s t U n) :
    ∃ x : top s t V n, ∃ y : top s t W n, send s t n v x - send s t n w y = z := by
  subst U
  exact decompose hs hi z

theorem trace_union (hs : Splits s t V W)
    (hi : Subsingleton (top s t (V ∩ W) (n+1)))
    (a : Module.Dual ℚ (top s t V n)) (b : Module.Dual ℚ (top s t W n))
    (agree : ∀ x : top s t (V ∩ W) n,
      a (send s t n inter_subset_left x) = b (send s t n inter_subset_right x)) :
    ∃ τ : Module.Dual ℚ (top s t (V ∪ W) n),
      (∀ x : top s t V n, τ (send s t n subset_union_left x) = a x) ∧
      (∀ y : top s t W n, τ (send s t n subset_union_right y) = b y) := by
  let f : top s t V n × top s t W n →ₗ[ℚ] top s t (V ∪ W) n :=
    (send s t n subset_union_left).coprod (-send s t n subset_union_right)
  have surj : Surjective f := by
    intro z
    obtain ⟨x,y,rfl⟩ := decompose hs hi z
    exact ⟨(x,y),(sub_eq_add_neg ..).symm⟩
  have ker : f.ker ≤ (a.coprod (-b)).ker := by
    rintro ⟨x,y⟩ e
    change send s t n (subset_union_left : V ⊆ V ∪ W) x + -send s t n subset_union_right y = 0 at e
    have m := IsCart.of_shortExact (compact_shortExact hs)
    obtain ⟨z,rfl,rfl⟩ := (m.mid_exact x y).mp (sub_eq_zero.mp ((sub_eq_add_neg ..).trans e))
    change a (send s t n inter_subset_left z) + -b (send s t n inter_subset_right z) = 0
    rw [agree,add_neg_cancel]
  let τ := f.ker.liftQ (a.coprod (-b)) ker ∘ₗ (f.quotKerEquivOfSurjective surj).symm.toLinearMap
  have e : ∀ x, τ (f x) = a.coprod (-b) x := by simp [τ]
  exact ⟨τ, fun x => by simpa [f] using e (x,0), fun y => by simpa [f] using e (0,-y)⟩

theorem trace_union_ext (hs : Splits s t V W)
    (hi : Subsingleton (top s t (V ∩ W) (n+1)))
    (a b : Module.Dual ℚ (top s t (V ∪ W) n))
    (ha : ∀ x : top s t V n, a (send s t n subset_union_left x) =
      b (send s t n subset_union_left x))
    (hb : ∀ y : top s t W n, a (send s t n subset_union_right y) =
      b (send s t n subset_union_right y)) : a = b := by
  ext z
  obtain ⟨x,y,rfl⟩ := decompose hs hi z
  rw [map_sub, map_sub, ha, hb]

open OpenPD.Gluing

/-- A trace on each member of a cover, including its saturated open
subsets, glues uniquely over finite unions. -/
theorem trace_finite {B : Set X → Prop}
    (spl : ∀ {V W : Set X}, IsOpen V → IsOpen W → Saturated s t V → Saturated s t W →
      Splits s t V W)
    (op : ∀ V, B V → IsOpen V) (sat : ∀ V, B V → Saturated s t V)
    (down : ∀ {V W : Set X}, B V → W ⊆ V → IsOpen W → Saturated s t W → B W)
    (high : ∀ V, B V → Subsingleton (top s t V (n+1)))
    (tr : ∀ V, B V → Module.Dual ℚ (top s t V n))
    (compat : ∀ V W hv hw (u : V ⊆ W) x, tr W hw (send s t n u x) = tr V hv x)
    (g : Generated B U) :
    ∃! τ : Module.Dual ℚ (top s t U n),
      ∀ V, ∀ hv : B V, ∀ v : V ⊆ U, ∀ x, τ (send s t n v x) = tr V hv x := by
  have genSat {T : Set X} (h : Generated B T) : Saturated s t T := by
    induction h with
    | empty => exact fun _ => Iff.rfl
    | insert h _ ih => exact (sat _ h).union ih
  induction g with
  | empty =>
    have hz (x : top s t ∅ n) : x = 0 := by
      obtain ⟨x,hx,rfl⟩ := cl_surj x
      have e : x = 0 := by
        apply forget_injective s t ∅ _
        rw [map_zero]
        apply GermSum.ext
        intro y
        rw [map_zero]
        exact (notMem_support _ _).mp fun hy => (support_forget _ _ x hy).elim
      subst x
      exact cl_zero
    refine ⟨0, ?_, ?_⟩
    · intro V _ v x
      obtain rfl := Set.eq_empty_of_subset_empty v
      rw [hz x, map_zero, map_zero, map_zero]
    · intro a _
      ext x
      rw [hz x, map_zero, map_zero]
  | @insert V W hv hw ih =>
    obtain ⟨b, hb, ub⟩ := ih
    have o := op V hv
    have p := hw.isOpen op
    have a := sat V hv
    have d := genSat hw
    have l : B (V ∩ W) := down hv inter_subset_left (o.inter p) (a.inter d)
    have m := spl o p a d
    have ag : ∀ z : top s t (V ∩ W) n,
        tr V hv (send s t n inter_subset_left z) = b (send s t n inter_subset_right z) := by
      intro z
      rw [compat _ _ l hv, hb _ l]
    obtain ⟨τ,hv',hw'⟩ := trace_union m (high _ l) _ _ ag
    refine ⟨τ, ?_, ?_⟩
    · intro T ht e x
      have ot := op _ ht
      have st := sat _ ht
      have htv := down ht (inter_subset_left : T ∩ V ⊆ T) (ot.inter o) (st.inter a)
      have htw := down ht (inter_subset_left : T ∩ W ⊆ T) (ot.inter p) (st.inter d)
      have hint := down htv (inter_subset_left : (T ∩ V) ∩ (T ∩ W) ⊆ T ∩ V)
        ((ot.inter o).inter (ot.inter p)) ((st.inter a).inter (st.inter d))
      have eq : (T ∩ V) ∪ (T ∩ W) = T := by rw [← inter_union_distrib_left, inter_eq_self_of_subset_left e]
      obtain ⟨y,w,rfl⟩ := decompose_eq
        (spl (ot.inter o) (ot.inter p) (st.inter a) (st.inter d)) (high _ hint) eq
        inter_subset_left inter_subset_left x
      have h1 : τ (send s t n (inter_subset_left.trans e) y) =
          tr T ht (send s t n inter_subset_left y) := by
        rw [← send_send (inter_subset_right : T ∩ V ⊆ V) subset_union_left, hv',
          compat _ _ htv hv, compat _ _ htv ht]
      have h2 : τ (send s t n (inter_subset_left.trans e) w) =
          tr T ht (send s t n inter_subset_left w) := by
        rw [← send_send (inter_subset_right : T ∩ W ⊆ W) subset_union_right, hw',
          hb _ htw, compat _ _ htw ht]
      rw [map_sub, map_sub, map_sub, send_send, send_send, h1, h2]
    · intro σ hσ
      have he : σ.comp (send s t n (subset_union_right : W ⊆ V ∪ W)) = b := by
        apply ub
        intro T ht e x
        rw [LinearMap.comp_apply, send_send, hσ _ ht]
      exact trace_union_ext m (high _ l) _ _ (fun x => (hσ _ hv _ x).trans (hv' x).symm)
        (fun y => (DFunLike.congr_fun he y).trans (hw' y).symm)

end StackMHS.Betti.GermSum.Sections
