module

public import StackMHS.Hodge.Scheme
public import StackMHS.Weights.ProjectiveResolution
public import StackMHS.Betti.Point.Limits

/-!
# Weights of projective schemes

For projective X, even singular or nonreduced, Hⁱ(X) has weights ≤ i.
In a proper excision square let Y be a smooth projective resolution,
Z the closed subset of X and E its inverse image in Y. Induct on i for
Hⁱ⁻¹(E), and on closed supports at fixed i for Hⁱ(Z). The two exact triples

  Hⁱ⁻¹(E) → Hⁱ(Y,E) → Hⁱ(Y),     Hⁱ(X,Z) → Hⁱ(X) → Hⁱ(Z)

then give the bound by strictness and excision. The only purity input is
for smooth projective schemes. Compare Deligne, *Théorie de Hodge III*,
§8.2, on the weights of singular varieties.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open OAI.NumberTheory.Transcendence

namespace StackMHS

namespace MHS.Hom

variable {U V Z : Type*} [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U]
  [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  [AddCommGroup Z] [Module ℚ Z] [FiniteDimensional ℚ Z]
  {L : MHS U} {M : MHS V} {N : MHS Z} (f : Hom L M) (g : Hom M N)

/-- An upper weight bound passes through a triple exact at the middle. -/
theorem weight_top_of_exact (he : Function.Exact f.toLinearMap g.toLinearMap)
    {n : ℤ} (hL : L.W n = ⊤) (hN : N.W n = ⊤) : M.W n = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨y, hy, hxy⟩ := g.isStrictW.exists_preimage (LinearMap.mem_range_self _ x)
    (show g.toLinearMap x ∈ N.W n by rw [hN]; exact Submodule.mem_top)
  obtain ⟨z,hz⟩ := (he (x - y)).mp (by rw [map_sub, hxy, sub_self])
  have h : x - y ∈ M.W n := f.mapW n ⟨z, hL.symm ▸ Submodule.mem_top, hz⟩
  exact (sub_add_cancel x y) ▸ (M.W n).add_mem h hy

end MHS.Hom

theorem MHSCat.weight_top_of_iso {A B : MHSCat} (e : A ≅ B) {n : ℤ}
    (h : B.str.W n = ⊤) : A.str.W n = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨y,hy⟩ := ((isIso_iff_bijective e.inv).mp inferInstance).surjective x
  exact (hom e.inv).mapW n ⟨y, h.symm ▸ Submodule.mem_top, hy⟩

namespace Betti

variable {K : Type} [Field K] (s : K →+* ℂ) (i : ℤ)

/-- Transfer bounds on the closed part in degree i−1 and the ambient
scheme in degree i to the relative group in degree i. -/
theorem schemePair_upper_of_bounds {D X : SchFT K} (z : D ⟶ X)
    {w : ℤ} (hD : (schemeMHS s (i - 1) D).W w = ⊤)
    (hX : (schemeMHS s i X).W w = ⊤) : (schemePair s i z).W w = ⊤ :=
  MHS.Hom.weight_top_of_exact _ _
    (relative_exact s (i - 1) z (sub_add_cancel i 1)).2.2 hD hX

/-- The upper bound in an abstract blowup square. The exceptional
scheme may carry its entire fiber-product scheme structure. -/
theorem scheme_upper_of_proper_excision {X Y Z : SchFT K}
    (p : Y ⟶ X) (z : Z ⟶ X) (he : IsProperExcision z.hom p.hom)
    {w : ℤ} (hY : (schemeMHS s i Y).W w = ⊤) (hZ : (schemeMHS s i Z).W w = ⊤)
    (hE : (schemeMHS s (i - 1) (pullback z p)).W w = ⊤) :
    (schemeMHS s i X).W w = ⊤ := by
  let e := relativeExcisionIso s i (pullback.snd z p) z p (pullback.fst z p)
    (.inl he) (SFT.pullback_hom z p) pullback.condition
  have h := schemePair_upper_of_bounds s i (pullback.snd z p) hE hY
  exact MHS.Hom.weight_top_of_exact _ _ (relative_exact s i z rfl).1
    (MHSCat.weight_top_of_iso e h) hZ

/-- The upper bound i on Hⁱ of any projective scheme. -/
theorem scheme_projective_upper (X : SchFT K) [IsProjective X.π] :
    (schemeMHS s i X).W i = ⊤ := by
  let : CharZero K := s.charZero
  by_cases hi : 0 ≤ i
  · induction i, hi using Int.leInduction generalizing X with
    | base => simpa only [mul_zero] using (scheme_weights s 0 X).2
    | succ i hi ih =>
      refine Geometry.induction_projective
        (fun Y => (schemeMHS s (i + 1) Y).W (i + 1) = ⊤)
        (fun Y _ _ => (scheme_pure s _ Y).above _ le_rfl) ?_ X
      intro B Y Z hb hy hsm hz p z he hZ
      apply scheme_upper_of_proper_excision s (i + 1) p z he
        ((scheme_pure s _ Y).above _ le_rfl) hZ
      have : IsClosedImmersion (pullback.snd z p).hom :=
        MorphismProperty.of_isPullback (P := @IsClosedImmersion)
          (SFT.pullback_hom z p) he.closed
      have : IsProjective (pullback z p).π := by
        rw [← (pullback.snd z p).over]
        exact IsProjective.comp_isClosedImmersion _ _
      rw [add_sub_cancel_right]
      exact top_unique ((ih _).ge.trans ((schemeMHS s i _).monoW (by omega)))
  · exact top_unique ((scheme_weights s i X).2.ge.trans
      ((schemeMHS s i X).monoW (by omega)))

/-- Relative cohomology of any arrow between projective schemes. -/
theorem schemePair_projective_upper {D X : SchFT K} [IsProjective D.π] [IsProjective X.π]
    (z : D ⟶ X) : (schemePair s i z).W i = ⊤ :=
  schemePair_upper_of_bounds s i z
    (top_unique ((scheme_projective_upper s (i - 1) D).ge.trans
      ((schemeMHS s (i - 1) D).monoW (by omega))))
    (scheme_projective_upper s i X)

end Betti
end StackMHS
