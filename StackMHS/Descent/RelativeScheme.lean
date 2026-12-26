module

public import StackMHS.Descent.RelativeDescent

/-!
# Smooth descent by lifting vertices

The map in degree n of a relative zero-coskeleton is a composite of n+1
base changes of the map in degree zero, up to isomorphism. This propagates
smoothness, étaleness and surjectivity. With these geometric properties
checked in degree zero we can apply Čech descent and the column comparison.
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
open OAI.NumberTheory.Transcendence.Betti
open scoped Simplicial

namespace StackMHS.Descent.RelativeVertices

variable {S : Scheme.{0}} {A B D E : SFT S}

private theorem property_of_lifts (P : MorphismProperty Scheme.{0})
    [P.IsStableUnderBaseChange]
    (hc : ∀ {X Y Z : Scheme.{0}} (g : X ⟶ Y) (k : Y ⟶ Z), P g → P k → P (g ≫ k))
    (his : ∀ {X Y : Scheme.{0}} (g : X ⟶ Y), IsIso g → P g)
    {p : A ⟶ B} (hp : P p.hom) {n : ℕ}
    (q : D ⟶ E) (v : Fin n → (E ⟶ B)) (u : Fin n → (D ⟶ A))
    (hu : ∀ i, u i ≫ p = q ≫ v i)
    (hl : ∀ (T : SFT S) (y : T ⟶ E) (z : Fin n → (T ⟶ A)),
      (∀ i, z i ≫ p = y ≫ v i) →
      ∃! x : T ⟶ D, x ≫ q = y ∧ ∀ i, x ≫ u i = z i) :
    P q.hom := by
  induction n generalizing E with
  | zero =>
    obtain ⟨r, ⟨hr, _⟩, _⟩ := hl E (𝟙 E) Fin.elim0 (fun i => i.elim0)
    have : IsIso q := by
      refine ⟨r, ?_, hr⟩
      apply (hl D q Fin.elim0 (fun i => i.elim0)).unique
      · exact ⟨by rw [Category.assoc, hr, Category.comp_id], fun i => i.elim0⟩
      · exact ⟨Category.id_comp _, fun i => i.elim0⟩
    exact his q.hom inferInstance
  | succ n ih =>
    let d := pullback.fst (v 0) p
    let e := pullback.snd (v 0) p
    let r := pullback.lift q (u 0) (hu 0).symm
    have hd : r ≫ d = q := pullback.lift_fst ..
    have he : r ≫ e = u 0 := pullback.lift_snd ..
    have hP : P d.hom := P.of_isPullback (SFT.pullback_hom (v 0) p).flip hp
    have hQ : P r.hom := by
      apply ih r (fun i => d ≫ v i.succ) (fun i => u i.succ)
      · intro i
        rw [hu, ← Category.assoc, hd]
      intro T y z hz
      let zs : Fin (n+1) → (T ⟶ A) := Fin.cons (y ≫ e) z
      have hs (i) : zs i ≫ p = (y ≫ d) ≫ v i := by
        cases i using Fin.cases with
        | zero =>
          change (y ≫ e) ≫ p = (y ≫ d) ≫ v 0
          rw [Category.assoc, Category.assoc, show e ≫ p = d ≫ v 0 from pullback.condition.symm]
        | succ i =>
          change z i ≫ p = (y ≫ d) ≫ v i.succ
          rw [hz, Category.assoc]
      obtain ⟨x, ⟨hx, hx'⟩, huniq⟩ := hl T (y ≫ d) zs hs
      refine ⟨x, ⟨?_, fun i => hx' i.succ⟩, ?_⟩
      · apply pullback.hom_ext
        · change (x ≫ r) ≫ d = y ≫ d
          rw [Category.assoc, hd, hx]
        · change (x ≫ r) ≫ e = y ≫ e
          rw [Category.assoc, he, hx']
          rfl
      · rintro x' ⟨hx₀, hx₁⟩
        apply huniq
        refine ⟨?_, ?_⟩
        · rw [← hd, ← Category.assoc, hx₀]
        · intro i
          cases i using Fin.cases with
          | zero =>
            change x' ≫ u 0 = y ≫ e
            rw [← he, ← Category.assoc, hx₀]
          | succ i => exact hx₁ i
    exact hd ▸ (show P (r ≫ d).hom from hc _ _ hQ hP)

variable {X Y : SimplicialObject (SFT S)} {f : X ⟶ Y}

/-- A multiplicative geometric property stable under pullback can be checked
in degree zero for a relative zero-coskeleton. -/
theorem Lifts.property (hf : Lifts f) (P : MorphismProperty Scheme.{0})
    [P.IsStableUnderBaseChange]
    (hc : ∀ {X Y Z : Scheme.{0}} (g : X ⟶ Y) (k : Y ⟶ Z), P g → P k → P (g ≫ k))
    (his : ∀ {X Y : Scheme.{0}} (g : X ⟶ Y), IsIso g → P g)
    (h : P (f.app (op ⦋0⦌)).hom) (n : ℕ) : P (f.app (op ⦋n⦌)).hom :=
  property_of_lifts P hc his h (f.app (op ⦋n⦌)) (vertex Y (n := n)) (vertex X)
    (vertex_naturality f) (hf n)

theorem Lifts.smooth (hf : Lifts f) [Smooth (f.app (op ⦋0⦌)).hom] (n : ℕ) :
    Smooth (f.app (op ⦋n⦌)).hom :=
  hf.property (@Smooth) (fun _ _ _ _ => by infer_instance)
    (fun _ _ => by infer_instance) inferInstance n

theorem Lifts.etale (hf : Lifts f) [Etale (f.app (op ⦋0⦌)).hom] (n : ℕ) :
    Etale (f.app (op ⦋n⦌)).hom :=
  hf.property (@Etale) (fun _ _ _ _ => by infer_instance)
    (fun _ _ => by infer_instance) inferInstance n

theorem Lifts.surjective (hf : Lifts f) [Surjective (f.app (op ⦋0⦌)).hom] (n : ℕ) :
    Surjective (f.app (op ⦋n⦌)).hom :=
  hf.property (@Surjective) (fun _ _ _ _ => by infer_instance)
    (fun _ _ => by infer_instance) inferInstance n

variable (s : S.pt ℂ) (R : Type) [Ring R] (a : ℤ)

/-- A smooth surjection on vertices suffices for descent in all degrees
when a simplex lifts uniquely once the vertex lifts are fixed. -/
theorem Lifts.bijective_of_smooth (hf : Lifts f)
    [Smooth (f.app (op ⦋0⦌)).hom] [Surjective (f.app (op ⦋0⦌)).hom] :
    Function.Bijective (SimplicialBetti.pullB s R a f) := by
  apply RelativeCech.bijective_of_comparison (SFT.anFunctor s) R a f hf
  intro i q
  let p := Arrow.mk (f.app (op ⦋i⦌))
  have : Surjective p.hom.hom := hf.surjective i
  have : Smooth p.hom.hom := hf.smooth i
  exact SchemeDescent.bijective_of_smooth s R q _ p (Iso.refl _)

end StackMHS.Descent.RelativeVertices
