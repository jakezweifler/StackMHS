module

public import StackMHS.Hodge.Rational

/-!
# Morphisms of rational mixed Hodge structures

Morphisms preserve the two filtrations. Compatibility with the conjugate
filtration follows from rationality. Strictness is a separate theorem.
-/

@[expose] public noncomputable section

namespace StackMHS.MHS

variable {U V V' V'' : Type*}
  [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U]
  [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  [AddCommGroup V'] [Module ℚ V'] [FiniteDimensional ℚ V']
  [AddCommGroup V''] [Module ℚ V''] [FiniteDimensional ℚ V'']

/-- A rational linear map compatible with W and F. -/
@[ext]
structure Hom (M : MHS V) (N : MHS V') where
  /-- The map of rational vector spaces. -/
  toLinearMap : V →ₗ[ℚ] V'
  /-- Preservation of the rational weight filtration. -/
  mapW (n : ℤ) : (M.W n).map toLinearMap ≤ N.W n
  /-- Preservation of the Hodge filtration after extending scalars. -/
  mapF (p : ℤ) : (M.F p).map (toLinearMap.baseChange ℂ) ≤ N.F p

namespace Hom

variable {L : MHS U} {M : MHS V} {N : MHS V'} {P : MHS V''}

instance : CoeFun (Hom M N) (fun _ => V → V') :=
  ⟨fun f => f.toLinearMap⟩

/-- Preservation of weights survives extension of scalars. -/
theorem mapWℂ (f : Hom M N) (n : ℤ) :
    (M.Wℂ n).map (f.toLinearMap.baseChange ℂ) ≤ N.Wℂ n := by
  rw [Wℂ, ← baseChange_map]
  exact Submodule.baseChange_mono ℂ (f.mapW n)

/-- A rational morphism preserves the conjugate Hodge filtration. -/
theorem mapG (f : Hom M N) (q : ℤ) :
    (M.G q).map (f.toLinearMap.baseChange ℂ) ≤ N.G q := by
  rw [Submodule.map_le_iff_le_comap]
  intro x hx
  rw [Submodule.mem_comap, G, mem_conjSub, conjC_natural]
  exact f.mapF q ⟨_, mem_conjSub.mp hx, rfl⟩

/-- Identity of a mixed Hodge structure. -/
def id (M : MHS V) : Hom M M where
  toLinearMap := LinearMap.id
  mapW _ := by simp
  mapF _ := by simp [LinearMap.baseChange_id]

/-- Composition of morphisms of mixed Hodge structures. -/
def comp (g : Hom N P) (f : Hom M N) : Hom M P where
  toLinearMap := g.toLinearMap.comp f.toLinearMap
  mapW n := by
    rw [Submodule.map_comp]
    exact (Submodule.map_mono (f.mapW n)).trans (g.mapW n)
  mapF p := by
    rw [LinearMap.baseChange_comp, Submodule.map_comp]
    exact (Submodule.map_mono (f.mapF p)).trans (g.mapF p)

@[simp] theorem id_toLinearMap (M : MHS V) : (id M).toLinearMap = LinearMap.id := rfl

@[simp] theorem comp_toLinearMap (g : Hom N P) (f : Hom M N) :
    (g.comp f).toLinearMap = g.toLinearMap.comp f.toLinearMap := rfl

@[simp] theorem id_apply (M : MHS V) (v : V) : id M v = v := rfl

@[simp] theorem comp_apply (g : Hom N P) (f : Hom M N) (v : V) : g.comp f v = g (f v) := rfl

@[simp] theorem id_comp (f : Hom M N) : (id N).comp f = f := by ext; rfl

@[simp] theorem comp_id (f : Hom M N) : f.comp (id M) = f := by ext; rfl

theorem comp_assoc (h : Hom N P) (g : Hom M N) (f : Hom L M) :
    (h.comp g).comp f = h.comp (g.comp f) := by ext; rfl

end Hom

end StackMHS.MHS
