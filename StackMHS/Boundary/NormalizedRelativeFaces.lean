module

public import StackMHS.Hodge.ComponentEqualizerRow
public import StackMHS.Boundary.CochainNaturality
public import StackMHS.Boundary.Ordinary

/-!
# Augmenting component cochains by the ambient term

The component coequalizer of each row describes its stable H⁰. A comparison
of the underlying cells respecting every face identifies positive arities
with this row complex shifted by one. The augmentation is the actual
restriction of H⁰, followed by pullback to vertices.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open StackMHS.Betti StackMHS.Betti.ComponentEqualizer StackMHS.Descent.SimplicialBetti
open scoped Simplicial

namespace StackMHS.Boundary.NormalizedRelative

variable (B : Branches.{0}) (Y : SimplicialObject (SimplicialObject (SchFT ℂ)))
    (faces : ∀ j : ℕ, B.Cell (j + 1) ≃ components (Y _⦋j⦌))
    (hδ : ∀ (j : ℕ) (i : Fin (j + 2)) (x : B.Cell (j + 2)),
      faces j (B.face i x) = ComponentEqualizer.map (Y.δ i) (faces (j + 1) x))

/-- Read a function on ordered branch cells as a function on row components. -/
def term (j : ℕ) : B.ordinary.X (j + 1) ≅ (cochains Y).X j :=
  (LinearEquiv.funCongrLeft ℚ ℚ (faces j).symm).toModuleIso

theorem term_apply (j : ℕ) (a : B.ordinary.X (j + 1)) (x : B.Cell (j + 1)) :
    ((term B Y faces j).hom.hom a : components (Y _⦋j⦌) → ℚ) (faces j x) =
      (a : B.Cell (j + 1) → ℚ) x :=
  congrArg (a : B.Cell (j + 1) → ℚ) ((faces j).symm_apply_apply x)

include hδ in
theorem term_d (j : ℕ) :
    (term B Y faces j).hom ≫ (cochains Y).d j (j + 1) =
      B.ordinary.d (j + 1) (j + 2) ≫ (term B Y faces (j + 1)).hom := by
  rw [Branches.ordinary_d]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  funext x
  obtain ⟨x, rfl⟩ := (faces (j + 1)).surjective x
  change (((cochains Y).d j (j + 1)).hom ((term B Y faces j).hom.hom a) :
      components (Y _⦋j + 1⦌) → ℚ) (faces (j + 1) x) =
    ((term B Y faces (j + 1)).hom.hom (B.d (j + 1) a) :
      components (Y _⦋j + 1⦌) → ℚ) (faces (j + 1) x)
  erw [term_apply, cochains_d_apply, Branches.d_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  erw [← hδ, term_apply]
  simp only [Branches.faceSign, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]

/-- The augmentation has no effect above degree one apart from the shift. -/
def shiftIso (n : ℕ) : B.ordinary.homology (n + 2) ≅ (cochains Y).homology (n + 1) :=
  Cochain.window B.ordinary (n + 1) ≪≫
    ShortComplex.homologyMapIso (ShortComplex.isoMk (term B Y faces n)
      (term B Y faces (n + 1)) (term B Y faces (n + 2))
      (term_d B Y faces hδ n) (term_d B Y faces hδ (n + 1))) ≪≫
    (Cochain.window (cochains Y) n).symm

variable {Z X : SimplicialObject (SchFT ℂ)} (u : Z ⟶ X)
  (v : Y _⦋0⦌ ⟶ Z) (ambient : B.Cell 0 ≃ components X)
  (h₀ : ∀ x : B.Cell 1, ambient (B.face (0 : Fin 1) x) =
    ComponentEqualizer.map (v ≫ u) (faces 0 x))

/-- Arity zero consists of one generator for each ambient component. -/
def initialTerm : B.ordinary.X 0 ≃ₗ[ℚ] HB complexBasePoint ℚ X 0 :=
  (LinearEquiv.funCongrLeft ℚ ℚ ambient.symm).trans (ComponentEqualizer.zeroEquiv X).symm

/-- Pullback of functions to the degree-zero row of the resolution. -/
def vertex : HB complexBasePoint ℚ Z 0 →ₗ[ℚ] (cochains Y).X 0 :=
  (ComponentEqualizer.functor.map v.op).hom.comp (ComponentEqualizer.zeroEquiv Z).toLinearMap

include h₀ in
theorem initial_d (a : B.ordinary.X 0) :
    (term B Y faces 0).toLinearEquiv (B.ordinary.d 0 1 a) =
      vertex Y v (pullB complexBasePoint ℚ 0 u (initialTerm B ambient a)) := by
  rw [Branches.ordinary_d]
  funext x
  obtain ⟨x, rfl⟩ := (faces 0).surjective x
  change ((term B Y faces 0).hom.hom (B.d 0 a) : components (Y _⦋0⦌) → ℚ) (faces 0 x) =
    ComponentEqualizer.zeroEquiv Z (pullB complexBasePoint ℚ 0 u (initialTerm B ambient a))
      (ComponentEqualizer.map v (faces 0 x))
  erw [term_apply, Branches.d_apply, zeroEquiv_naturality, ← ComponentEqualizer.map_comp, ← h₀]
  erw [Fintype.sum_eq_single (0 : Fin 1) (fun i hi => False.elim (hi (Subsingleton.elim _ _)))]
  simp only [Branches.faceSign, Fin.val_zero, pow_zero, one_mul,
    initialTerm, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  exact congrArg (a : B.Cell 0 → ℚ) (ambient.symm_apply_apply _).symm

variable (inj : Function.Injective (ComponentEqualizer.functor.map v.op).hom)
    (ex : Function.Exact (ComponentEqualizer.functor.map v.op).hom ((cochains Y).d 0 1).hom)

include inj in
theorem vertex_injective : Function.Injective (vertex Y v) :=
  inj.comp (ComponentEqualizer.zeroEquiv Z).injective

include hδ ex in
theorem vertex_cycles (a : B.ordinary.X 1) :
    B.ordinary.d 1 2 a = 0 ↔ (term B Y faces 0).toLinearEquiv a ∈ LinearMap.range (vertex Y v) := by
  have hd : (term B Y faces 1).toLinearEquiv (B.ordinary.d 1 2 a) =
      ((cochains Y).d 0 1).hom ((term B Y faces 0).toLinearEquiv a) :=
    congrArg (fun f => f.hom a) (term_d B Y faces hδ 0).symm
  erw [← (term B Y faces 1).toLinearEquiv.map_eq_zero_iff, hd, ex]
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨b, rfl⟩ := (ComponentEqualizer.zeroEquiv Z).surjective b
    exact ⟨b, hb⟩
  · rintro ⟨b, hb⟩
    exact ⟨ComponentEqualizer.zeroEquiv Z b, hb⟩

include h₀ inj in
theorem initial_cycles (a : B.ordinary.X 0) :
    B.ordinary.d 0 1 a = 0 ↔ initialTerm B ambient a ∈
      LinearMap.range (LinearMap.ker (pullB complexBasePoint ℚ 0 u)).subtype := by
  rw [Submodule.range_subtype, LinearMap.mem_ker,
    ← (term B Y faces 0).toLinearEquiv.map_eq_zero_iff,
    initial_d B Y faces u v ambient h₀,
    ← (vertex_injective Y v inj).eq_iff (a := pullB complexBasePoint ℚ 0 u
      (initialTerm B ambient a)), map_zero]

/-- The kernel of H⁰ restriction computes the augmented degree zero. -/
def augmentationKernel :
    B.ordinary.homology 0 ≃ₗ[ℚ] LinearMap.ker (pullB complexBasePoint ℚ 0 u) :=
  Cochain.initial _ (initialTerm B ambient) _ (Submodule.subtype_injective _)
    (initial_cycles B Y faces u v ambient h₀ inj)

/-- The cokernel of H⁰ restriction computes the augmented degree one. -/
def vertexQuotient :
    B.ordinary.homology 1 ≃ₗ[ℚ] HB complexBasePoint ℚ Z 0 ⧸
      LinearMap.range (pullB complexBasePoint ℚ 0 u) :=
  Cochain.quotient _ 0 (term B Y faces 0).toLinearEquiv _ (vertex_injective Y v inj)
    (vertex_cycles B Y faces hδ v ex) (initialTerm B ambient) _
    (initial_d B Y faces u v ambient h₀)

end StackMHS.Boundary.NormalizedRelative
