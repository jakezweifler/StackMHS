module

public import StackMHS.Descent.RelativeVertices
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Comparing a full subnerve with a cartesian simplicial subobject

A simplicial map with unique lifts from the vertices is determined by
its map in degree zero. We need the case where the other model is the
pullback of a subobject along every vertex. The isomorphism lives over
the ambient simplicial object.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite
open scoped Simplicial

namespace StackMHS.Descent.RelativeVertices

variable {C : Type*} [Category* C] {X Y Z : SimplicialObject C}
    {f : X ⟶ Y} {g : Z ⟶ Y} (hf : Lifts f)
    (hg : ∀ {a b : SimplexCategoryᵒᵖ} (u : a ⟶ b),
      IsPullback (g.app a) (Z.map u) (Y.map u) (g.app b))
    [Mono (g.app (op ⦋0⦌))]
    (e : X _⦋0⦌ ≅ Z _⦋0⦌) (he : e.hom ≫ g.app (op ⦋0⦌) = f.app (op ⦋0⦌))

include hf in
/-- A monomorphism on vertices is levelwise monic for a full subnerve. -/
theorem Lifts.mono_app (h₀ : Mono (f.app (op ⦋0⦌))) (n : ℕ) :
    Mono (f.app (op ⦋n⦌)) := by
  constructor
  intro T a b hab
  apply hf.ext hab
  intro i
  rw [← cancel_mono (f.app (op ⦋0⦌)), Category.assoc, Category.assoc,
    vertex_naturality, ← Category.assoc, ← Category.assoc, hab]

include hf hg he in
theorem Lifts.exists_iso_at (n : ℕ) :
    ∃ u : X _⦋n⦌ ≅ Z _⦋n⦌, u.hom ≫ g.app (op ⦋n⦌) = f.app (op ⦋n⦌) := by
  have hp : IsPullback (g.app (op ⦋n⦌)) (vertex Z 0) (vertex Y 0) (g.app (op ⦋0⦌)) :=
    hg (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op
  have hm : Mono (f.app (op ⦋0⦌)) := by rw [← he]; infer_instance
  have := hf.mono_app hm n
  have := hp.mono_fst_of_mono
  have h : f.app (op ⦋n⦌) ≫ vertex Y 0 = (vertex X 0 ≫ e.hom) ≫ g.app (op ⦋0⦌) := by
    rw [Category.assoc, he, vertex_naturality]
  let a := hp.lift _ _ h
  have ha : a ≫ g.app (op ⦋n⦌) = f.app (op ⦋n⦌) := hp.lift_fst ..
  obtain ⟨b, ⟨hb, _⟩, _⟩ := hf n (Z _⦋n⦌) (g.app (op ⦋n⦌))
    (fun i => vertex Z i ≫ e.inv) (fun i => by
      rw [Category.assoc, ← he, Iso.inv_hom_id_assoc, vertex_naturality])
  refine ⟨⟨a, b, ?_, ?_⟩, ha⟩
  · rw [← cancel_mono (f.app (op ⦋n⦌)), Category.assoc, hb, ha, Category.id_comp]
  · rw [← cancel_mono (g.app (op ⦋n⦌)), Category.assoc, ha, hb, Category.id_comp]

include hf hg he in
/-- The degree-zero comparison extends to a unique comparison over the base. -/
theorem Lifts.existsUnique_iso :
    ∃! u : X ≅ Z, u.hom ≫ g = f := by
  choose a ha using hf.exists_iso_at hg e he
  have hm (b : SimplexCategoryᵒᵖ) : Mono (g.app b) :=
    (hg (SimplexCategory.const ⦋0⦌ b.unop 0).op).mono_fst_of_mono
  have h (b : SimplexCategoryᵒᵖ) : (a b.unop.len).hom ≫ g.app b = f.app b := ha b.unop.len
  let u : X ≅ Z := NatIso.ofComponents (fun b => a b.unop.len) (by
    intro i j v
    rw [← cancel_mono (g.app j), Category.assoc, h j, Category.assoc, g.naturality,
      ← Category.assoc, h i, f.naturality])
  have hu : u.hom ≫ g = f := by ext b : 1; exact h b
  refine ⟨u, hu, ?_⟩
  intro v hv
  apply Iso.ext
  ext b : 1
  rw [← cancel_mono (g.app b), ← NatTrans.comp_app, ← NatTrans.comp_app, hv, hu]

end StackMHS.Descent.RelativeVertices
