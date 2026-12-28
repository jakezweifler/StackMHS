module

public import StackMHS.Boundary.Chains
public import Mathlib.Logic.Function.Coequalizer

/-!
# Coequalizers of diagrams of ordered branches

The levelwise quotient keeps the same faces, signed chains and augmentation.
-/

@[expose] public noncomputable section

open Function.Coequalizer

universe u v w

namespace StackMHS.Boundary.Branches

variable {A : Branches.{u}} {B : Branches.{v}} (s t : Hom A B)

/-- Identify the two images of every cell on the overlap. -/
def coequalizer : Branches.{v} where
  Cell n := Function.Coequalizer (s.app n) (t.app n)
  pull {m n} f := desc _ _ (Function.Coequalizer.mk (s.app m) (t.app m) ∘ B.pull f) (by
    funext x
    simp only [Function.comp_apply, ← s.naturality, ← t.naturality]
    exact condition _ _ _)
  pull_refl {n} x := by
    obtain ⟨a, rfl⟩ := mk_surjective _ _ x
    simp only [desc_mk, Function.comp_apply, pull_refl]
  pull_trans {l m n} f g x := by
    obtain ⟨a, rfl⟩ := mk_surjective _ _ x
    simp only [desc_mk, Function.comp_apply, pull_trans]

/-- Send a cell in the chart to the corresponding cell of the quotient. -/
def project : Hom B (coequalizer s t) where
  app n := Function.Coequalizer.mk (s.app n) (t.app n)
  naturality _ _ := rfl

theorem project_surjective (n : ℕ) : Function.Surjective ((project s t).app n) :=
  mk_surjective _ _

theorem project_eq {n : ℕ} (x : A.Cell n) :
    (project s t).app n (s.app n x) = (project s t).app n (t.app n x) :=
  condition _ _ x

instance finite_coequalizer (n : ℕ) [Finite (B.Cell n)] :
    Finite ((coequalizer s t).Cell n) := Finite.of_surjective _ (project_surjective s t n)

/-- Descent along a pair of maps is compatible with every branch injection. -/
def descend {C : Branches.{w}} (g : Hom B C)
    (h : ∀ n x, g.app n (s.app n x) = g.app n (t.app n x)) :
    Hom (coequalizer s t) C where
  app n := desc _ _ (g.app n) (funext (h n))
  naturality {m n} f x := by
    obtain ⟨a, rfl⟩ := project_surjective s t n x
    rw [← Hom.naturality]
    exact g.naturality _ _

@[simp] theorem descend_project {C : Branches.{w}} (g : Hom B C)
    (h : ∀ n x, g.app n (s.app n x) = g.app n (t.app n x)) (n : ℕ) (x : B.Cell n) :
    (descend s t g h).app n ((project s t).app n x) = g.app n x := rfl

theorem descend_ext {C : Branches.{w}} {g h : Hom (coequalizer s t) C}
    (he : ∀ n x, g.app n ((project s t).app n x) = h.app n ((project s t).app n x)) :
    g = h := by
  apply Hom.ext
  funext n x
  obtain ⟨a, rfl⟩ := project_surjective s t n x
  exact he n a

/-- Direct precomposition is the inverse left action, with the same sign. -/
theorem generator_precompose (B : Branches.{v}) {n : ℕ} (σ : Equiv.Perm (Fin n))
    (x : B.Cell n) : B.generator (B.pull σ.toEmbedding x) = permSign σ • B.generator x := by
  change B.generator (B.relabel σ⁻¹ x) = _
  rw [generator_relabel]
  simp [permSign]

end StackMHS.Boundary.Branches
