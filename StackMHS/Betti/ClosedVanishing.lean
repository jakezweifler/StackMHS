module

public import StackMHS.Betti.An.Eval
public import StackMHS.Betti.An.SFT
public import StackMHS.Betti.An.Arrow
public import StackMHS.Betti.Singular.Interior

/-!
# Vanishing of singular cochains on arbitrary supports

The support is a set of underlying scheme points. A cochain vanishes there
when its restriction to the corresponding subset of the analytic fiber is
zero. Extension along a closed embedding can preserve every vanishing
condition simultaneously, by extending each simplex function by zero.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Betti

namespace StackMHS.Boundary.ClosedCover

variable {S : Scheme.{0}} {Y Z : SFT S} (s : S.pt ℂ)
  {A : Type} [AddCommGroup A] {i j : ℤ}

/-- Singular cochains of the analytic fiber. -/
abbrev complex (A : Type) [AddCommGroup A] (Z : SFT S) := cochain A (Z.pt s)

/-- The pullback on cochains. -/
abbrev res (A : Type) [AddCommGroup A] (f : Y ⟶ Z) := pull A (f.an s)

/-- Vanishing on simplices whose images are supported on U. -/
def Vanish (U : Set Z.X) (c : (complex s A Z).E i) : Prop :=
  (Test.res (X := Test.all (Z.pt s)) (A := A) {x | x.val.support ∈ U}).f i c = 0

theorem vanish_iff (U : Set Z.X) (n : ℕ) (c : (complex s A Z).E n) :
    Vanish s U c ↔ ∀ t : C(simplex n, Z.pt s),
      (∀ x, (t x).val.support ∈ U) → Betti.eval n rfl c t = 0 :=
  Test.res_zero_iff (X := Test.all (Z.pt s)) (A := A)
    (U := {x | x.val.support ∈ U}) n rfl c

variable {s} {U V : Set Z.X} {c d : (complex s A Z).E i}

theorem Vanish.mono (hc : Vanish s U c) (h : V ⊆ U) : Vanish s V c :=
  Test.res_zero_mono (X := Test.all (Z.pt s)) (A := A) (c := c)
    (V := {x | x.val.support ∈ U}) (U := {x | x.val.support ∈ V}) hc (fun _ hx => h hx)

theorem Vanish.sub (hc : Vanish s U c) (hd : Vanish s U d) : Vanish s U (c - d) := by
  unfold Vanish at *
  rw [map_sub, hc, hd, sub_self]

theorem Vanish.add (hc : Vanish s U c) (hd : Vanish s U d) : Vanish s U (c + d) := by
  unfold Vanish at *
  rw [map_add, hc, hd, add_zero]

theorem Vanish.differential (hc : Vanish s U c) (e : i + 1 = j) : Vanish s U ((complex s A Z).d e c) := by
  unfold Vanish at *
  rw [← Cx.Hom.comm, hc, map_zero]

theorem vanish_zero : Vanish s U (0 : (complex s A Z).E i) := map_zero _

theorem Vanish.res (hc : Vanish s U c) (f : Y ⟶ Z) :
    Vanish s (f.hom ⁻¹' U) ((res s A f).f i c) := by
  cases i with
  | negSucc _ => rw [Subsingleton.elim ((ClosedCover.res s A f).f _ c) 0]; exact vanish_zero
  | ofNat n =>
    rw [vanish_iff] at hc ⊢
    exact fun t ht => hc ((f.an s).comp t) ht

/-- Restricting to a closed subscheme detects exactly vanishing on its support. -/
theorem res_zero_iff (f : Y ⟶ Z) [IsClosedImmersion f.hom] :
    (res s A f).f i c = 0 ↔ Vanish s (Set.range f.hom) c := by
  let t : Test.all (Y.pt s) ⟶ Test.all (Z.pt s) :=
    Test.singular.map (TopCat.ofHom (f.an s))
  have hr : Set.range t.map = {x : Z.pt s | x.val.support ∈ Set.range f.hom} :=
    f.hom.range_an_support (s := s) f.over
  have h := (Test.reflects_all t).pull_zero_iff (A := A) (i := i) (f.isEmbedding_pt s) c
  rw [hr] at h
  exact h

/-- Zero extension can simultaneously preserve vanishing on every set in the
ambient scheme. This does not assert that extension commutes with d. -/
theorem extend (f : Y ⟶ Z) [IsClosedImmersion f.hom] (x : (complex s A Y).E i) :
    ∃ y : (complex s A Z).E i, (res s A f).f i y = x ∧
      ∀ U : Set Z.X, Vanish s (f.hom ⁻¹' U) x → Vanish s U y := by
  classical
  cases i with
  | negSucc _ => exact ⟨0, Subsingleton.elim .., fun _ _ => vanish_zero⟩
  | ofNat n =>
    obtain ⟨b, hb⟩ := pull_surjective (f.an s) (f.isEmbedding_pt s).injective x
    let lift : C(simplex n, Y.pt s) → C(simplex n, Z.pt s) := (f.an s).comp
    let y : (complex s A Z).E n := fun t => if t ∈ Set.range lift then b t else 0
    refine ⟨y, ?_, ?_⟩
    · refine Betti.eval_ext n rfl fun t => ?_
      change (if lift t ∈ Set.range lift then b (lift t) else 0) = _
      rw [ite_eq_left (Set.mem_range_self t)]
      exact congrFun hb t
    · intro U h
      rw [vanish_iff] at h ⊢
      intro t ht
      change (if t ∈ Set.range lift then b t else 0) = 0
      split
      · rename_i h'
        obtain ⟨a, rfl⟩ := h'
        exact (congrFun hb a).trans (h a ht)
      · rfl

end StackMHS.Boundary.ClosedCover
