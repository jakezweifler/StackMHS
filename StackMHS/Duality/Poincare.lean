module

public import StackMHS.Duality.Assembly
public import StackMHS.Hodge.Scheme
public import StackMHS.Hodge.CompactAction
import StackMHS.Betti.An.Etale

/-!
# Rational Poincaré duality for smooth schemes

On a compactification the pairing is cup product followed by the complex
orientation trace. The signed Künneth component of the diagonal inverts it.
Compatibility with refinements makes the pairing independent of the model.
The graph of an isomorphism gives naturality even if it does not extend to
an isomorphism of the chosen compactifications.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Betti

namespace StackMHS

open Compactification Betti
open scoped Compactification.Extension StackMHS.Betti

variable {K : Type} [Field K] (s : K →+* ℂ) {U V : SchFT K}
    {d : ℕ} {r m : ℤ} (h : r + m = 2 * (d : ℤ))

/-- Only the open part needs to be smooth and of pure dimension. -/
theorem Compactification.pdPair (A : Compactification U) [Smooth U.π]
    (hd : ∀ x : U.X, U.π.rdim x = d) : SFT.PDPair A.inclusion A.j d where
  closed := inferInstance
  openImm := inferInstance
  range := by rw [A.range_inclusion, compl_compl]
  proper := inferInstance
  smooth := inferInstance
  dim := hd

namespace Betti

variable [Nonempty (Compactification U)] [Nonempty (Compactification V)]

/-- Evaluate using the comparison of compact supports with the given proper model. -/
def poincareOn (A : Compactification U) :
    cohom ℚ (U.pt (Sp.pt s)) r →ₗ[ℚ] compactSupport s m U →ₗ[ℚ] ℚ :=
  (dualPair (R := ℚ) (A.inclusion.an (Sp.pt s)) (A.j.an (Sp.pt s)) d h).compl₁₂
    LinearMap.id (MHSCat.hom (compactSupportIso s m U A).hom).toLinearMap

theorem poincareOn_perfect (A : Compactification U) [Smooth U.π]
    (hd : ∀ x : U.X, U.π.rdim x = d) :
    (poincareOn s h A).IsPerfPair := by
  have hp := (((A.pdPair hd).compactPair (Sp.pt s)).isInverse ℚ
    (A.ambient.mvFinite (Sp.pt s)) (A.boundary.mvFinite (Sp.pt s)) h).isPerfPair
  exact LinearMap.IsPerfPair.compl₁₂
    (dualPair (R := ℚ) (A.inclusion.an (Sp.pt s)) (A.j.an (Sp.pt s)) d h)
    (LinearEquiv.refl ℚ _) (MHSCat.forget.mapIso (compactSupportIso s m U A)).toLinearEquiv

omit [Nonempty (Compactification U)] [Nonempty (Compactification V)] in
private theorem bijective_an (g : U ⟶ V) [IsIso g] :
    Function.Bijective (g.an (Sp.pt s)) := by
  have left : Function.LeftInverse ((inv g).an (Sp.pt s)) (g.an (Sp.pt s)) := by
    intro x
    rw [← ContinuousMap.comp_apply, ← SFT.comp_an, IsIso.hom_inv_id, SFT.id_an]
    rfl
  have right : Function.RightInverse ((inv g).an (Sp.pt s)) (g.an (Sp.pt s)) := by
    intro x
    rw [← ContinuousMap.comp_apply, ← SFT.comp_an, IsIso.inv_hom_id, SFT.id_an]
    rfl
  exact ⟨left.injective, right.surjective⟩

/-- Compatibility with maps of pairs inducing isomorphisms on the open parts. -/
theorem poincareOn_pull [Smooth U.π] [Smooth V.π]
    (hu : ∀ x : U.X, U.π.rdim x = d) (hv : ∀ x : V.X, V.π.rdim x = d)
    {A : Compactification U} {B : Compactification V}
    (g : U ⟶ V) [IsIso g] (l : Extension A B g)
    (x : cohom ℚ (V.pt (Sp.pt s)) r) (y : compactSupport s m V) :
    poincareOn s h A (pullH ℚ (g.an (Sp.pt s)) r x) (MHSCat.hom (properPull s m g) y) =
      poincareOn s h B x y := by
  have eq := congrArg (fun f => MHSCat.hom f y) (properPull_model s m l)
  change dualPair (R := ℚ) _ _ d h _ (MHSCat.hom (properPull s m g ≫
    (compactSupportIso s m U A).hom) y) = _
  rw [eq]
  exact ((A.pdPair hu).compactPair (Sp.pt s)).dualPair_relPullH h
    ((B.pdPair hv).compactPair (Sp.pt s)) _ _ (SFT.Hom.anSquare (Sp.pt s) l.boundary_comm)
    _ (SFT.an_comm (Sp.pt s) l.comm) (bijective_an s g)
    (g.hom.holIsoAt_an g.over) x (MHSCat.hom (compactSupportIso s m V B).hom y)

/-- Pulling back along a refinement does not change any pairing value. -/
theorem poincareOn_refine [Smooth U.π] (hd : ∀ x : U.X, U.π.rdim x = d)
    {A B : Compactification U} (f : A ⟶ B) : poincareOn s h A = poincareOn s h B := by
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  have e := poincareOn_pull s h hd hd (𝟙 U) f.extension x y
  rw [SFT.id_an, pullH_id, properPull_id] at e
  exact e

/-- The canonical rational pairing with compact supports in complementary degrees. -/
def poincarePairing (U : SchFT K) [Nonempty (Compactification U)]
    {d : ℕ} {r m : ℤ} (h : r + m = 2 * (d : ℤ)) :
    cohom ℚ (U.pt (Sp.pt s)) r →ₗ[ℚ] compactSupport s m U →ₗ[ℚ] ℚ :=
  poincareOn s h (Classical.arbitrary _)

/-- Any compactification computes the same pairing. -/
theorem poincarePairing_model [Smooth U.π] (hd : ∀ x : U.X, U.π.rdim x = d)
    (A : Compactification U) : poincarePairing s U h = poincareOn s h A :=
  let B := Classical.arbitrary (Compactification U)
  (poincareOn_refine s h hd (first B A)).symm.trans (poincareOn_refine s h hd (second B A))

/-- Simultaneous pullback along an isomorphism preserves the pairing. -/
theorem poincarePairing_pull [Smooth U.π] [Smooth V.π]
    (hu : ∀ x : U.X, U.π.rdim x = d) (hv : ∀ x : V.X, V.π.rdim x = d)
    (g : U ⟶ V) [IsIso g] (x : cohom ℚ (V.pt (Sp.pt s)) r) (y : compactSupport s m V) :
    poincarePairing s U h (pullH ℚ (g.an (Sp.pt s)) r x) (MHSCat.hom (properPull s m g) y) =
      poincarePairing s V h x y := by
  let A := Classical.arbitrary (Compactification U)
  let B := Classical.arbitrary (Compactification V)
  rw [poincarePairing_model s h hu (graphClosure A B g)]
  exact poincareOn_pull s h hu hv g (graphSecond A B g) x y

section Smooth

variable (X : SchFT K) [Nonempty (Compactification X)]
    {n : ℕ} {i j : ℤ} (e : i + j = 2 * (n : ℤ)) [Smooth X.π]
    (hd : ∀ x : X.X, X.π.rdim x = n)

include hd in
theorem poincarePairing_perfect : (poincarePairing s X e).IsPerfPair :=
  poincareOn_perfect s e (Classical.arbitrary _) hd

/-- Rational Poincaré duality, with the library's proper-pair model of compact supports. -/
def poincareEquiv :
    cohom ℚ (X.pt (Sp.pt s)) i ≃ₗ[ℚ] Module.Dual ℚ (compactSupport s j X) :=
  letI := poincarePairing_perfect s X e hd
  LinearEquiv.ofBijective (poincarePairing s X e) (LinearMap.IsPerfPair.bijective_left _)

@[simp] theorem poincareEquiv_apply (x : cohom ℚ (X.pt (Sp.pt s)) i) (y : compactSupport s j X) :
    poincareEquiv s X e hd x y = poincarePairing s X e x y := rfl

include hd in
theorem poincarePairing_invariant {G : Type} [Group G] (a : G →* End X) (g : G)
    (x : cohom ℚ (X.pt (Sp.pt s)) i) (y : compactSupport s j X) :
    poincarePairing s X e (singularAction s i a g x) (compactAction s j a g y) =
      poincarePairing s X e x y := by
  have := action_isIso a g⁻¹
  exact poincarePairing_pull s e hd hd (a g⁻¹).asHom x y

end Smooth

end Betti

end StackMHS
