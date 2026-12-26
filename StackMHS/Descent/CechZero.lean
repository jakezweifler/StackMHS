module

public import StackMHS.Descent.Equalizer
public import StackMHS.Betti.Singular.Point
public import Mathlib.AlgebraicTopology.CechNerve
public import Mathlib.Topology.Category.TopCat.Limits.Basic
public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Topology.IsLocalHomeomorph

/-!
# Descent in degree zero for a Čech nerve of spaces

Singular H⁰ is the module of functions on path components. The first two
Čech levels enforce constancy on fibers. To descend path invariance to
the base we use local continuous sections, or a quotient map whose source
is locally path connected. Merely knowing that a map is surjective would
not justify this step.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Betti
open StackMHS.Descent.SimplicialBetti
open scoped Simplicial

namespace StackMHS.Descent.CechZero

variable {E B : TopCat.{0}} (p : E ⟶ B)

/-- The actual Čech nerve formed using the wide pullbacks in TopCat. -/
abbrev nerve : SimplicialObject TopCat.{0} := (Arrow.mk p).cechNerve

/-- The augmentation at a fixed simplicial degree. -/
abbrev base (n : ℕ) : (nerve p) _⦋n⦌ ⟶ B :=
  WidePullback.base (objs := fun _ : Fin (n + 1) => E) (fun _ => p)

/-- Projection to one member of the tuple over the common base. -/
abbrev proj (n : ℕ) (i : Fin (n + 1)) : (nerve p) _⦋n⦌ ⟶ E :=
  WidePullback.π (objs := fun _ : Fin (n + 1) => E) (fun _ => p) i

theorem proj_comp (n : ℕ) (i : Fin (n + 1)) : proj p n i ≫ p = base p n :=
  WidePullback.π_arrow _ _

theorem face_base (i : Fin 2) : (nerve p).δ i ≫ base p 0 = base p 1 :=
  WidePullback.lift_base _ _ _ _

theorem face_proj (i : Fin 2) :
    (nerve p).δ i ≫ proj p 0 0 = proj p 1 ((SimplexCategory.δ i).toOrderHom 0) :=
  WidePullback.lift_π _ _ _ _ _

/-- A point upstairs defines a vertex in the Čech nerve. -/
def vertex : E ⟶ (nerve p) _⦋0⦌ :=
  WidePullback.lift (objs := fun _ : Fin 1 => E) (arrows := fun _ => p) p
    (fun _ => 𝟙 E) (fun _ => Category.id_comp p)

@[simp] theorem vertex_base : vertex p ≫ base p 0 = p :=
  WidePullback.lift_base _ _ _ _

@[simp] theorem vertex_base_apply (e : E) : base p 0 (vertex p e) = p e :=
  ConcreteCategory.congr_hom (vertex_base p) e

theorem vertex_ext {A : TopCat.{0}} {f g : A ⟶ (nerve p) _⦋0⦌}
    (h : f ≫ proj p 0 0 = g ≫ proj p 0 0) : f = g := by
  refine WidePullback.hom_ext (objs := fun _ : Fin 1 => E) (fun _ => p) f g ?_ ?_
  · intro j
    rw [Fin.eq_zero j]
    exact h
  · change f ≫ base p 0 = g ≫ base p 0
    rw [← proj_comp p 0 0, ← Category.assoc, ← Category.assoc, h]

/-- Every pair of vertices over the same base point bounds a Čech 1-simplex. -/
theorem exists_edge (x y : (nerve p) _⦋0⦌) (h : base p 0 x = base p 0 y) :
    ∃ z : (nerve p) _⦋1⦌, (nerve p).δ (0 : Fin 2) z = x ∧ (nerve p).δ (1 : Fin 2) z = y := by
  let A := TopCat.of PUnit.{1}
  let f : A ⟶ (nerve p) _⦋0⦌ := TopCat.const x
  let g : A ⟶ (nerve p) _⦋0⦌ := TopCat.const y
  have hfg : f ≫ base p 0 = g ≫ base p 0 := by
    ext
    exact h
  let feet : Fin 2 → (A ⟶ E) := ![g ≫ proj p 0 0, f ≫ proj p 0 0]
  have hw : ∀ i, feet i ≫ p = f ≫ base p 0 := by
    intro i
    fin_cases i
    · change (g ≫ proj p 0 0) ≫ p = _
      rw [Category.assoc, proj_comp, hfg]
    · change (f ≫ proj p 0 0) ≫ p = _
      rw [Category.assoc, proj_comp]
  let edge : A ⟶ (nerve p) _⦋1⦌ :=
    WidePullback.lift (objs := fun _ : Fin 2 => E) (arrows := fun _ => p)
      (f ≫ base p 0) feet hw
  have he (i : Fin 2) : edge ≫ proj p 1 i = feet i := WidePullback.lift_π _ _ _ _ i
  have hx : edge ≫ (nerve p).δ (0 : Fin 2) = f := by
    apply vertex_ext
    rw [Category.assoc, face_proj, he]
    rfl
  have hy : edge ≫ (nerve p).δ (1 : Fin 2) = g := by
    apply vertex_ext
    rw [Category.assoc, face_proj, he]
    rfl
  exact ⟨edge PUnit.unit, ConcreteCategory.congr_hom hx PUnit.unit,
    ConcreteCategory.congr_hom hy PUnit.unit⟩

/-- A cover with continuous sections on neighborhoods of every point.
Only the section on the indicated neighborhood is used. -/
def HasLocalSections : Prop :=
  ∀ y : B, ∃ U ∈ 𝓝 y, ∃ s : B → E, ContinuousOn s U ∧ ∀ z ∈ U, p (s z) = z

theorem HasLocalSections.surjective (h : HasLocalSections p) :
    Function.Surjective p := by
  intro y
  obtain ⟨U, hU, s, _, hs⟩ := h y
  exact ⟨s y, hs y (mem_of_mem_nhds hU)⟩

theorem hasLocalSections_of_split (s : B ⟶ E) (hs : s ≫ p = 𝟙 B) : HasLocalSections p :=
  fun _ => ⟨Set.univ, Filter.univ_mem, s, s.hom.continuous.continuousOn,
    fun z _ => ConcreteCategory.congr_hom hs z⟩

theorem hasLocalSections_of_localHomeomorph (hs : Function.Surjective p)
    (hl : IsLocalHomeomorph p) : HasLocalSections p := by
  intro y
  obtain ⟨x, rfl⟩ := hs y
  obtain ⟨e, hx, h⟩ := hl x
  have hy : p x ∈ e.target := by
    rw [h]
    exact e.map_source hx
  exact ⟨e.target, e.open_target.mem_nhds hy, e.symm, e.continuousOn_symm,
    fun z hz => by rw [h]; exact e.right_inv hz⟩

section Paths

variable {A : Type*} (g : B → A)
  (hg : ∀ x y : E, Joined x y → g (p x) = g (p y))

include hg in
/-- A path in the base need not lift globally. Local sections lift it near
each parameter, making g locally constant along the path. -/
theorem joined_of_localSections (h : HasLocalSections p) (x y : B) (hxy : Joined x y) :
    g x = g y := by
  obtain ⟨γ⟩ := hxy
  let : LocallyPathConnectedSpace unitInterval :=
    (convex_Icc (𝕜 := ℝ) (0 : ℝ) 1).locallyPathConnectedSpace
  have hγ : IsLocallyConstant (g ∘ γ) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro t
    obtain ⟨U, hU, s, hs, hps⟩ := h (γ t)
    have hv : γ ⁻¹' U ∈ 𝓝 t := γ.continuous.continuousAt.preimage_mem_nhds hU
    have hc : ContinuousOn (s ∘ γ) (γ ⁻¹' U) :=
      hs.comp γ.continuous.continuousOn (Set.mapsTo_preimage _ _)
    filter_upwards [pathComponentIn_mem_nhds hv] with r hr
    have hj : JoinedIn (γ ⁻¹' U) t r := hr
    have he := hg _ _ (hj.map hc).joined
    simp only [Function.comp_apply] at he
    have hrU : r ∈ γ ⁻¹' U := pathComponentIn_subset hr
    rw [hps _ (mem_of_mem_nhds hU), hps _ hrU] at he
    exact he.symm
  simpa only [Function.comp_apply, Path.source, Path.target] using
    hγ.apply_eq_of_preconnectedSpace 0 1

include hg in
/-- For quotient maps with locally path connected source, fiberwise descent
of a path-invariant function is locally constant on the base. -/
theorem locallyConstant_of_quotient [LocallyPathConnectedSpace E]
    (h : IsQuotientMap p) : IsLocallyConstant g := by
  have he : IsLocallyConstant (g ∘ p) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    filter_upwards [(IsOpen.pathComponent x).mem_nhds (Joined.refl x)] with y hy
    exact (hg x y hy).symm
  exact fun s => h.isCoinducing.isOpen_preimage.mp (he s)

include hg in
theorem joined_of_quotient [LocallyPathConnectedSpace E]
    (h : IsQuotientMap p) (x y : B) (hxy : Joined x y) : g x = g y := by
  obtain ⟨γ⟩ := hxy
  have hγ := (locallyConstant_of_quotient p g hg h).comp_continuous γ.continuous
  simpa only [Function.comp_apply, Path.source, Path.target] using
    hγ.apply_eq_of_preconnectedSpace 0 1

end Paths

section Comparison

variable (R : Type) [Ring R]

/-- Degree-zero singular cohomology of the actual simplicial Čech nerve. -/
abbrev nerveH0 : AddCommGrpCat.{0} := HS (𝟭 TopCat) R (nerve p) 0

/-- Both face maps to degree zero have the same composite with the augmentation. -/
theorem pull_base_mem (x : cohom R B 0) :
    pullH R (base p 0).hom 0 x ∈ faceEqualizer (𝟭 TopCat) R (nerve p) := by
  rw [mem_faceEqualizer]
  apply value_ext
  intro z
  simp only [pullH_apply, value_pull]
  exact congrArg (fun y : B => value y x)
    ((ConcreteCategory.congr_hom (face_base p 0) z).trans
      (ConcreteCategory.congr_hom (face_base p 1) z).symm)

/-- Augmentation pullback to the Čech nerve in degree zero. -/
def comparison : cohom R B 0 →ₗ[R] nerveH0 p R :=
  (equalizerEquiv (𝟭 TopCat) R (nerve p)).symm.toLinearMap.comp
    ((pullH R (base p 0).hom 0).codRestrict _ (pull_base_mem p R))

@[simp] theorem restrictZero_comparison (x : cohom R B 0) :
    restrictZero (𝟭 TopCat) R (nerve p) (comparison p R x) =
      pullH R (base p 0).hom 0 x :=
  congrArg Subtype.val ((equalizerEquiv (𝟭 TopCat) R (nerve p)).apply_symm_apply
    ⟨_, pull_base_mem p R x⟩)

/-- The value of a degree-zero class at a vertex of the Čech nerve. -/
def atVertex (x : nerveH0 p R) (z : (nerve p) _⦋0⦌) : R :=
  value z (restrictZero (𝟭 TopCat) R (nerve p) x)

@[simp] theorem atVertex_comparison (x : cohom R B 0) (z : (nerve p) _⦋0⦌) :
    atVertex p R (comparison p R x) z = value (base p 0 z) x := by
  rw [atVertex, restrictZero_comparison, pullH_apply, value_pull]

/-- The two face pullbacks force the same value at any two vertices above
a given base point. -/
theorem atVertex_fiber (x : nerveH0 p R) (z w : (nerve p) _⦋0⦌)
    (h : base p 0 z = base p 0 w) : atVertex p R x z = atVertex p R x w := by
  obtain ⟨t, rfl, rfl⟩ := exists_edge p z w h
  have he := (mem_faceEqualizer (𝟭 TopCat) R (nerve p) _).mp
    (equalizerEquiv (𝟭 TopCat) R (nerve p) x).property
  have hh := congrArg (value t) he
  simp only [pullH_apply, value_pull, equalizerEquiv_apply] at hh
  exact hh

theorem comparison_injective (hs : Function.Surjective p) :
    Function.Injective (comparison p R) := by
  intro a b h
  apply value_ext
  intro y
  obtain ⟨z, rfl⟩ := hs y
  have hh := congrArg (fun x => atVertex p R x (vertex p z)) h
  simp only [atVertex_comparison, vertex_base_apply] at hh
  exact hh

/-- The remaining condition after descent as a set function is path
invariance on the base. The next theorems prove it for concrete covers. -/
theorem comparison_surjective_of_paths (hs : Function.Surjective p)
    (hpaths : ∀ g : B → R, (∀ x y : E, Joined x y → g (p x) = g (p y)) →
      ∀ x y : B, Joined x y → g x = g y) :
    Function.Surjective (comparison p R) := by
  intro x
  obtain ⟨s, hps⟩ := hs.hasRightInverse
  let g : B → R := fun y => atVertex p R x (vertex p (s y))
  have hg (z : (nerve p) _⦋0⦌) : g (base p 0 z) = atVertex p R x z :=
    atVertex_fiber p R x _ _ ((vertex_base_apply p _).trans (hps _))
  have hp (z : E) : g (p z) = atVertex p R x (vertex p z) := by
    rw [← vertex_base_apply p z]
    exact hg _
  have hj : ∀ z w : E, Joined z w → g (p z) = g (p w) := by
    intro z w h
    rw [hp, hp]
    exact value_joined _ (h.map (vertex p).hom.continuous)
  obtain ⟨a, ha⟩ := exists_value g (hpaths g hj)
  refine ⟨a, restrictZero_injective (𝟭 TopCat) R (nerve p) ?_⟩
  apply value_ext
  intro z
  exact (atVertex_comparison p R a z).trans ((ha _).trans (hg z))

/-- H⁰ descent for maps admitting local continuous sections. -/
def ofLocalSections (h : HasLocalSections p) : cohom R B 0 ≃ₗ[R] nerveH0 p R :=
  LinearEquiv.ofBijective (comparison p R)
    ⟨comparison_injective p R (h.surjective p),
      comparison_surjective_of_paths p R (h.surjective p)
        (fun g hg => joined_of_localSections p g hg h)⟩

/-- In particular a surjective local homeomorphism gives descent in degree
zero, with no local path connectedness hypothesis on either space. -/
def ofLocalHomeomorph (hs : Function.Surjective p) (hl : IsLocalHomeomorph p) :
    cohom R B 0 ≃ₗ[R] nerveH0 p R :=
  ofLocalSections p R (hasLocalSections_of_localHomeomorph p hs hl)

/-- Degree-zero descent for a split continuous map. -/
def ofSplit (s : B ⟶ E) (hs : s ≫ p = 𝟙 B) :
    cohom R B 0 ≃ₗ[R] nerveH0 p R :=
  ofLocalSections p R (hasLocalSections_of_split p s hs)

/-- Degree-zero descent for a quotient map with locally path connected source. -/
def ofQuotient [LocallyPathConnectedSpace E] (h : IsQuotientMap p) :
    cohom R B 0 ≃ₗ[R] nerveH0 p R :=
  LinearEquiv.ofBijective (comparison p R)
    ⟨comparison_injective p R h.surjective,
      comparison_surjective_of_paths p R h.surjective
        (fun g hg => joined_of_quotient p g hg h)⟩


/-- Natural under arbitrary commuting squares of spaces, including
refinements and pullbacks of covers. -/
theorem comparison_natural {E' B' : TopCat.{0}} {q : E' ⟶ B'}
    (f : Arrow.mk p ⟶ Arrow.mk q) (x : cohom R B' 0) :
    pullS (𝟭 TopCat) R 0 (Arrow.mapCechNerve f) (comparison q R x) =
      comparison p R (pullH R f.right.hom 0 x) := by
  apply restrictZero_injective (𝟭 TopCat) R (nerve p)
  rw [restrictZero_natural, restrictZero_comparison, restrictZero_comparison]
  apply value_ext
  intro z
  simp only [pullH_apply, value_pull]
  have h : (Arrow.mapCechNerve f).app (op ⦋0⦌) ≫ base q 0 =
      base p 0 ≫ f.right := WidePullback.lift_base _ _ _ _
  exact congrArg (fun y : B' => value y x) (ConcreteCategory.congr_hom h z)

/-- Inverse descent is compatible with refinements by other covers with local sections. -/
theorem ofLocalSections_symm_natural {E' B' : TopCat.{0}} {q : E' ⟶ B'}
    (f : Arrow.mk p ⟶ Arrow.mk q) (h : HasLocalSections p) (h' : HasLocalSections q)
    (x : nerveH0 q R) :
    (ofLocalSections p R h).symm (pullS (𝟭 TopCat) R 0 (Arrow.mapCechNerve f) x) =
      pullH R f.right.hom 0 ((ofLocalSections q R h').symm x) := by
  apply (ofLocalSections p R h).injective
  rw [LinearEquiv.apply_symm_apply]
  change _ = comparison p R _
  rw [← comparison_natural p R f]
  exact congrArg _ ((ofLocalSections q R h').apply_symm_apply x).symm

end Comparison

end StackMHS.Descent.CechZero
