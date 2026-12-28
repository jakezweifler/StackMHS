module

public import StackMHS.Descent.RelativeVertices
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Extending the comparison of objects and arrows to simplices

For a simplicial object over a base diagram, suppose each simplex is
specified by the base simplex and a lift of its last vertex. Then a
comparison in degrees zero and one extends to every degree. To see
compatibility with any other vertex, restrict to the edge joining it
to the last vertex.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite
open scoped Simplicial

namespace StackMHS.Descent.RelativeVertices

variable {C : Type*} [Category* C] {X Y Z : SimplicialObject C}
  {f : X ⟶ Z} {g : Y ⟶ Z}

/-- Having a lift of the last vertex specifies a lift of the simplex. -/
def LastPullback (f : X ⟶ Z) : Prop :=
  ∀ n, IsPullback (f.app (op ⦋n⦌)) (vertex X (Fin.last n)) (vertex Z (Fin.last n))
    (f.app (op ⦋0⦌))

variable (hf : LastPullback f) (hg : LastPullback g)
  (a : X _⦋0⦌ ≅ Y _⦋0⦌) (ha : a.hom ≫ g.app (op ⦋0⦌) = f.app (op ⦋0⦌))
  (b : X _⦋1⦌ ⟶ Y _⦋1⦌) (hb : b ≫ g.app (op ⦋1⦌) = f.app (op ⦋1⦌))
  (h₀ : b ≫ vertex Y (0 : Fin 2) = vertex X (0 : Fin 2) ≫ a.hom)
  (h₁ : b ≫ vertex Y (1 : Fin 2) = vertex X (1 : Fin 2) ≫ a.hom)

include hf hg ha in
theorem LastPullback.isoAt (n : ℕ) :
    ∃ e : X _⦋n⦌ ≅ Y _⦋n⦌, e.hom ≫ g.app (op ⦋n⦌) = f.app (op ⦋n⦌) ∧
      e.hom ≫ vertex Y (Fin.last n) = vertex X (Fin.last n) ≫ a.hom := by
  let m := Fin.last n
  have hu : f.app (op ⦋n⦌) ≫ vertex Z m =
      (vertex X m ≫ a.hom) ≫ g.app (op ⦋0⦌) := by
    rw [Category.assoc, ha, vertex_naturality]
  have hv : g.app (op ⦋n⦌) ≫ vertex Z m =
      (vertex Y m ≫ a.inv) ≫ f.app (op ⦋0⦌) := by
    rw [Category.assoc, ← ha, Iso.inv_hom_id_assoc, vertex_naturality]
  let u := (hg n).lift _ _ hu
  let v := (hf n).lift _ _ hv
  have u₁ : u ≫ g.app (op ⦋n⦌) = f.app (op ⦋n⦌) := (hg n).lift_fst ..
  have u₂ : u ≫ vertex Y m = vertex X m ≫ a.hom := (hg n).lift_snd ..
  have v₁ : v ≫ f.app (op ⦋n⦌) = g.app (op ⦋n⦌) := (hf n).lift_fst ..
  have v₂ : v ≫ vertex X m = vertex Y m ≫ a.inv := (hf n).lift_snd ..
  refine ⟨⟨u, v, (hf n).hom_ext ?_ ?_, (hg n).hom_ext ?_ ?_⟩, u₁, u₂⟩
  · rw [Category.assoc, v₁, u₁, Category.id_comp]
  · rw [Category.assoc, v₂, ← Category.assoc, u₂, Category.assoc, Iso.hom_inv_id,
      Category.comp_id, Category.id_comp]
  · rw [Category.assoc, u₁, v₁, Category.id_comp]
  · rw [Category.assoc, u₂, ← Category.assoc, v₂, Category.assoc, Iso.inv_hom_id,
      Category.comp_id, Category.id_comp]

include hg hb h₀ h₁ in
theorem LastPullback.allVertices {n : ℕ} (e : X _⦋n⦌ ⟶ Y _⦋n⦌)
    (he : e ≫ g.app (op ⦋n⦌) = f.app (op ⦋n⦌))
    (hl : e ≫ vertex Y (Fin.last n) = vertex X (Fin.last n) ≫ a.hom)
    (i : Fin (n+1)) : e ≫ vertex Y i = vertex X i ≫ a.hom := by
  let r := SimplexCategory.mkOfLe i (Fin.last n) (Fin.le_last i)
  have hr : e ≫ Y.map r.op = X.map r.op ≫ b := by
    apply (hg 1).hom_ext
    · rw [Category.assoc, g.naturality, ← Category.assoc, he, Category.assoc, hb, f.naturality]
    · change _ ≫ vertex Y (1 : Fin 2) = _ ≫ vertex Y (1 : Fin 2)
      rw [Category.assoc, map_vertex, Category.assoc, h₁, map_vertex_assoc]
      exact hl
  have hv := congrArg (· ≫ vertex Y (0 : Fin 2)) hr
  rw [Category.assoc, map_vertex, Category.assoc, h₀, map_vertex_assoc] at hv
  exact hv

private theorem self_vertex (X : SimplicialObject C) :
    vertex X (Fin.last 0) = 𝟙 _ := by
  have h : SimplexCategory.const ⦋0⦌ ⦋0⦌ (Fin.last 0) = 𝟙 _ := by
    ext i
    fin_cases i
    rfl
  unfold vertex
  rw [h, op_id, X.map_id]

include hf hg ha hb h₀ h₁ in
/-- An isomorphism in degree zero compatible with both ends of every
arrow extends to a simplicial isomorphism over the base. -/
theorem LastPullback.exists_iso :
    ∃ e : X ≅ Y, e.hom ≫ g = f ∧ e.hom.app (op ⦋0⦌) = a.hom ∧
      e.hom.app (op ⦋1⦌) = b := by
  choose e he hl using hf.isoAt hg a ha
  have hv := fun n => hg.allVertices a b hb h₀ h₁ (e n).hom (he n) (hl n)
  have hn {m n : ℕ} (r : ⦋m⦌ ⟶ ⦋n⦌) :
      X.map r.op ≫ (e m).hom = (e n).hom ≫ Y.map r.op := by
    apply (hg m).hom_ext
    · rw [Category.assoc, he, f.naturality, Category.assoc, g.naturality,
        ← Category.assoc, he]
    · rw [Category.assoc, hv, map_vertex_assoc, Category.assoc, map_vertex, hv]
  let c : X ≅ Y := NatIso.ofComponents (fun i => e i.unop.len) (fun u => hn u.unop)
  refine ⟨c, ?_, ?_, (hg 1).hom_ext ((he 1).trans hb.symm) ((hl 1).trans h₁.symm)⟩
  · ext i : 1
    exact he i.unop.len
  · change (e 0).hom = a.hom
    simpa only [self_vertex, Category.id_comp, Category.comp_id] using hl 0

end StackMHS.Descent.RelativeVertices
