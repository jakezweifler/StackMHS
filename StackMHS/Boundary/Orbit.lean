module

public import StackMHS.Boundary.CoinvariantComplex
public import StackMHS.Boundary.Chains
public import Mathlib.GroupTheory.GroupAction.Defs

/-!
# Orbit complexes of symmetric Δ-complexes

A group action commuting with all branch restrictions acts on ordered
cells in each degree. Their orbits again form a symmetric Δ-complex.
Taking signed coinvariants for permutations and taking group coinvariants
commute. This identifies the signed chains of the actual orbit complex
with the quotient of the original signed chains, even when elements of the
group reverse cell orientations.
-/

@[expose] public noncomputable section

open CategoryTheory Representation

universe u

namespace StackMHS.Boundary.Branches

/-- A left action by endomorphisms of an augmented symmetric Δ-complex. -/
structure Action (B : Branches.{u}) (G : Type*) [Group G] where
  act : G → Hom B B
  one : act 1 = Hom.id B
  mul : ∀ g h, act (g * h) = (act g).comp (act h)

namespace Action

variable {B : Branches.{u}} {G : Type*} [Group G] (a : Action B G) {m n : ℕ}

/-- The action on the ordered n-branch cells. -/
@[instance_reducible] def onCells (n : ℕ) : MulAction G (B.Cell n) where
  smul g x := (a.act g).app n x
  one_smul x := by change (a.act 1).app n x = x; rw [a.one]; rfl
  mul_smul g h x := by
    change (a.act (g * h)).app n x = _
    rw [a.mul]
    rfl

/-- Orbit equivalence relation on n-branch cells. -/
abbrev rel (n : ℕ) : Setoid (B.Cell n) :=
  letI := a.onCells n
  MulAction.orbitRel G (B.Cell n)

/-- Orbit of a cell. -/
def orbit (x : B.Cell n) : Quotient (a.rel n) := Quotient.mk _ x

theorem orbit_eq_iff (x y : B.Cell n) :
    a.orbit x = a.orbit y ↔ ∃ g, (a.act g).app n y = x := Quotient.eq

@[simp] theorem orbit_act (g : G) (x : B.Cell n) :
    a.orbit ((a.act g).app n x) = a.orbit x :=
  (a.orbit_eq_iff _ _).mpr ⟨g, rfl⟩

theorem orbit_surjective (n : ℕ) : Function.Surjective (a.orbit (n := n)) :=
  Quotient.mk_surjective

/-- Restrictions descend because each element acts by a morphism. -/
def restrict (i : Fin m ↪ Fin n) : Quotient (a.rel n) → Quotient (a.rel m) :=
  Quotient.map (B.pull i) (by
    intro x y h
    obtain ⟨g, hg⟩ : ∃ g, (a.act g).app n y = x := h
    exact ⟨g, ((a.act g).naturality i y).trans (congrArg (B.pull i) hg)⟩)

@[simp] theorem restrict_orbit (i : Fin m ↪ Fin n) (x : B.Cell n) :
    a.restrict i (a.orbit x) = a.orbit (B.pull i x) := rfl

/-- Quotient symmetric Δ-complex, including the augmentation. -/
abbrev quotient : Branches.{u} where
  Cell n := Quotient (a.rel n)
  pull := a.restrict
  pull_refl := by
    intro n x
    obtain ⟨x, rfl⟩ := a.orbit_surjective n x
    rw [a.restrict_orbit, B.pull_refl]
  pull_trans := by
    intro l m n i j x
    obtain ⟨x, rfl⟩ := a.orbit_surjective n x
    rw [a.restrict_orbit, a.restrict_orbit, a.restrict_orbit, B.pull_trans]

/-- Projection onto orbits, as a morphism of augmented complexes. -/
def projection : Hom B a.quotient where
  app _ := a.orbit
  naturality _ _ := rfl

theorem finite_cells [Finite (B.Cell n)] : Finite (a.quotient.Cell n) :=
  Finite.of_surjective _ (a.orbit_surjective n)

/-- The induced action on signed chains. -/
def onChains : G →* CategoryTheory.End B.chains where
  toFun g := .of (a.act g).chainsMap
  map_one' := by rw [a.one, Hom.chainsMap_id]; rfl
  map_mul' g h := by rw [a.mul, Hom.chainsMap_comp]; rfl

/-- The projection on signed chains identifies translates. -/
theorem projection_act (n : ℕ) (g : G) :
    (a.projection.onChains n).comp (GroupComplex.term a.onChains n g) =
      a.projection.onChains n := by
  apply B.chains_ext
  intro x
  change a.projection.onChains n ((a.act g).onChains n (B.generator x)) = _
  rw [Hom.onChains_generator, Hom.onChains_generator, Hom.onChains_generator]
  exact congrArg a.quotient.generator (a.orbit_act g x)

/-- Signed chains commute with the orbit projection. -/
def fromCoinvariants (n : ℕ) :
    (GroupComplex.term a.onChains n).Coinvariants →ₗ[ℚ] a.quotient.Chains n :=
  Coinvariants.lift _ (a.projection.onChains n) (a.projection_act n)

@[simp] theorem fromCoinvariants_mk (x : B.Chains n) :
    a.fromCoinvariants n (Coinvariants.mk _ x) = a.projection.onChains n x := rfl

/-- Assign a signed chain class to an orbit of ordered cells. -/
def orbitGenerator (n : ℕ) : a.quotient.Cell n → (GroupComplex.term a.onChains n).Coinvariants :=
  Quotient.lift (fun x : B.Cell n => Coinvariants.mk _ (B.generator x)) (by
    intro x y h
    obtain ⟨g, rfl⟩ : ∃ g, (a.act g).app n y = x := h
    rw [← Hom.onChains_generator]
    exact Coinvariants.mk_self_apply (GroupComplex.term a.onChains n) g (B.generator y))

@[simp] theorem orbitGenerator_orbit (x : B.Cell n) :
    a.orbitGenerator n (a.orbit x) = Coinvariants.mk _ (B.generator x) := rfl

theorem orbitGenerator_relabel (σ : Equiv.Perm (Fin n)) (x : a.quotient.Cell n) :
    a.orbitGenerator n (a.quotient.relabel σ x) = permSign σ • a.orbitGenerator n x := by
  obtain ⟨x, rfl⟩ := a.orbit_surjective n x
  change Coinvariants.mk _ (B.generator (B.relabel σ x)) = _
  rw [generator_relabel, map_smul, orbitGenerator_orbit]

/-- The inverse takes a representative of each orbit in signed coinvariants. -/
def toCoinvariants (n : ℕ) :
    a.quotient.Chains n →ₗ[ℚ] (GroupComplex.term a.onChains n).Coinvariants :=
  a.quotient.lift (a.orbitGenerator n) a.orbitGenerator_relabel

@[simp] theorem toCoinvariants_generator (x : B.Cell n) :
    a.toCoinvariants n (a.quotient.generator (a.orbit x)) = Coinvariants.mk _ (B.generator x) :=
  a.quotient.lift_generator _ _ _

/-- The two natural maps are inverse in each degree. -/
def termEquiv (n : ℕ) :
    (GroupComplex.term a.onChains n).Coinvariants ≃ₗ[ℚ] a.quotient.Chains n :=
  LinearEquiv.ofLinearMap (a.fromCoinvariants n) (a.toCoinvariants n)
    (by
      apply a.quotient.chains_ext
      intro z
      obtain ⟨x, rfl⟩ := a.orbit_surjective n z
      rw [LinearMap.comp_apply, a.toCoinvariants_generator, a.fromCoinvariants_mk,
        Hom.onChains_generator]
      rfl)
    (by
      apply Coinvariants.hom_ext
      apply B.chains_ext
      intro x
      change a.toCoinvariants n (a.projection.onChains n (B.generator x)) = _
      rw [Hom.onChains_generator]
      exact a.toCoinvariants_generator x)

/-- The canonical chain isomorphism from group coinvariants to the orbit complex. -/
def chainsIso : GroupComplex.quotient a.onChains ≅ a.quotient.chains :=
  HomologicalComplex.Hom.isoOfComponents (fun n => (a.termEquiv n).toModuleIso) (by
    intro i j _
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    obtain ⟨x, rfl⟩ := Coinvariants.mk_surjective (GroupComplex.term a.onChains i) z
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (a.projection.chainsMap.comm i j)) x)

@[reassoc] theorem projection_chainsIso :
    GroupComplex.projection a.onChains ≫ a.chainsIso.hom = a.projection.chainsMap := by
  apply HomologicalComplex.hom_ext
  intro n
  rfl

/-- An odd permutation fixing an orbit of ordered cells kills its generator. -/
theorem generator_zero_of_odd (x : B.Cell n) (g : G) (σ : Equiv.Perm (Fin n))
    (hσ : permSign σ = -1) (h : B.relabel σ x = (a.act g).app n x) :
    a.quotient.generator (a.orbit x) = 0 :=
  a.quotient.generator_eq_zero_of_odd hσ ((congrArg a.orbit h).trans (a.orbit_act g x))

variable [Finite G]

/-- Orbit homology is canonically the space of group coinvariants in
the signed homology of the original complex. -/
def orbitHomology (n : ℕ) :
    (GroupComplex.homology a.onChains n).Coinvariants ≃ₗ[ℚ] a.quotient.chains.homology n :=
  (GroupComplex.homologyEquiv a.onChains n).trans
    (HomologicalComplex.homologyMapIso a.chainsIso n).toLinearEquiv

@[simp] theorem orbitHomology_mk (n : ℕ) (x : B.chains.homology n) :
    a.orbitHomology n (Coinvariants.mk _ x) =
      HomologicalComplex.homologyMap a.projection.chainsMap n x := by
  change HomologicalComplex.homologyMap a.chainsIso.hom n
    (HomologicalComplex.homologyMap (GroupComplex.projection a.onChains) n x) = _
  rw [← ModuleCat.comp_apply, ← HomologicalComplex.homologyMap_comp, a.projection_chainsIso]

end Action

end StackMHS.Boundary.Branches
