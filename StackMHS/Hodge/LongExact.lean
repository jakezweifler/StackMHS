module

public import StackMHS.Hodge.ExactAt
public import StackMHS.Hodge.Cx.Exact
import Mathlib.Algebra.Exact.Basic

/-!
# Long exact sequences in rational mixed Hodge structures

The rational forgetful functor detects exactness. Use the additive long
exact sequence interface for the underlying groups and prove that each
weight, graded weight and Hodge level again gives a long exact sequence.
-/

@[expose] public noncomputable section

open CategoryTheory OAI.NumberTheory.Transcendence

namespace StackMHS.MHSCat

universe u

theorem exact_of_iso {A B C X Y Z : MHSCat.{u}}
    (f : A ⟶ B) (g : B ⟶ C) (f' : X ⟶ Y) (g' : Y ⟶ Z)
    (a : A ≅ X) (b : B ≅ Y) (c : C ≅ Z)
    (ef : f ≫ b.hom = a.hom ≫ f') (eg : g ≫ c.hom = b.hom ≫ g')
    (h : Function.Exact (hom f').toLinearMap (hom g').toLinearMap) :
    Function.Exact (hom f).toLinearMap (hom g).toLinearMap := by
  apply (LinearMap.exact_iff_of_surjective_of_bijective_of_injective
    _ _ (hom f').toLinearMap (hom g').toLinearMap (hom a.hom).toLinearMap
    (hom b.hom).toLinearMap (hom c.hom).toLinearMap _ _
    ((isIso_iff_bijective a.hom).mp inferInstance).2
    ((isIso_iff_bijective b.hom).mp inferInstance)
    ((isIso_iff_bijective c.hom).mp inferInstance).1).mpr h
  · exact congrArg (fun k : A ⟶ Y => (hom k).toLinearMap) ef.symm
  · exact congrArg (fun k : B ⟶ Z => (hom k).toLinearMap) eg.symm

variable {A B C : ℤ → MHSCat.{u}} (f : ∀ i, A i ⟶ B i) (g : ∀ i, B i ⟶ C i)
    (δ : ∀ ⦃i j⦄, i + 1 = j → (C i ⟶ A j))

/-- Exactness of all adjacent triples on the underlying rational groups. -/
abbrev LongExact : Prop :=
  Cx.LES (fun i => (hom (f i)).toLinearMap.toAddMonoidHom)
    (fun i => (hom (g i)).toLinearMap.toAddMonoidHom)
    (fun {_ _} h => (hom (δ h)).toLinearMap.toAddMonoidHom)

namespace LongExact

theorem of_iso {X Y Z : ℤ → MHSCat.{u}}
    (f' : ∀ i, X i ⟶ Y i) (g' : ∀ i, Y i ⟶ Z i)
    (δ' : ∀ ⦃i j⦄, i + 1 = j → (Z i ⟶ X j))
    (a : ∀ i, A i ≅ X i) (b : ∀ i, B i ≅ Y i) (c : ∀ i, C i ≅ Z i)
    (ef : ∀ i, f i ≫ (b i).hom = (a i).hom ≫ f' i)
    (eg : ∀ i, g i ≫ (c i).hom = (b i).hom ≫ g' i)
    (eδ : ∀ {i j} (h : i + 1 = j), δ h ≫ (a j).hom = (c i).hom ≫ δ' h)
    (he : LongExact f' g' δ') : LongExact f g δ where
  left {i j} h := exact_of_iso _ _ _ _ (c i) (a j) (b j) (eδ h) (ef j) (he.left h)
  mid i := exact_of_iso _ _ _ _ (a i) (b i) (c i) (ef i) (eg i) (he.mid i)
  right {i j} h := exact_of_iso _ _ _ _ (b i) (c i) (a j) (eg i) (eδ h) (he.right h)

variable {f g δ} (he : LongExact f g δ)
include he

theorem weight (n : ℤ) :
    Cx.LES (fun i => ((hom (f i)).weightMap n).toAddMonoidHom)
      (fun i => ((hom (g i)).weightMap n).toAddMonoidHom)
      (fun {_ _} h => ((hom (δ h)).weightMap n).toAddMonoidHom) where
  left {_ j} h := MHS.Hom.weight_exact (hom (δ h)) (hom (f j)) (he.left h) n
  mid i := MHS.Hom.weight_exact (hom (f i)) (hom (g i)) (he.mid i) n
  right {i _} h := MHS.Hom.weight_exact (hom (g i)) (hom (δ h)) (he.right h) n

theorem grWeight (n : ℤ) :
    Cx.LES (fun i => ((hom (f i)).grWeightMap n).toAddMonoidHom)
      (fun i => ((hom (g i)).grWeightMap n).toAddMonoidHom)
      (fun {_ _} h => ((hom (δ h)).grWeightMap n).toAddMonoidHom) where
  left {_ j} h := MHS.Hom.grWeight_exact (hom (δ h)) (hom (f j)) (he.left h) n
  mid i := MHS.Hom.grWeight_exact (hom (f i)) (hom (g i)) (he.mid i) n
  right {i _} h := MHS.Hom.grWeight_exact (hom (g i)) (hom (δ h)) (he.right h) n

theorem hodge (n : ℤ) :
    Cx.LES (fun i => ((hom (f i)).hodgeMap n).toAddMonoidHom)
      (fun i => ((hom (g i)).hodgeMap n).toAddMonoidHom)
      (fun {_ _} h => ((hom (δ h)).hodgeMap n).toAddMonoidHom) where
  left {_ j} h := MHS.Hom.hodge_exact (hom (δ h)) (hom (f j)) (he.left h) n
  mid i := MHS.Hom.hodge_exact (hom (f i)) (hom (g i)) (he.mid i) n
  right {i _} h := MHS.Hom.hodge_exact (hom (g i)) (hom (δ h)) (he.right h) n

end LongExact
end StackMHS.MHSCat
