module

public import StackMHS.Boundary.StratumCells
public import StackMHS.Boundary.Subcomplex

/-!
# The symmetric Δ-complex of distinct strata

An ordered p-branch cell for p > 0 is an injection of p labels into the
finite indexing set of a closed cover together with a path component of
the associated intersection. The maps are induced by restriction over
the union. The augmentation uses components of the ambient scheme.

Including these cells into the full ordered Čech diagram induces an
isomorphism of signed chain complexes. Repeated tuples may therefore be
discarded before taking signed chains or cohomology.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry
open StackMHS.Weights.SimplicialTower

namespace StackMHS.Boundary.ClosedFamily

variable {S : Scheme.{0}} {Z X : SFT S} {ι : Type} [Finite ι] (D : ClosedFamily Z ι)
  (s : S.pt ℂ) (u : Z ⟶ X) {n m : ℕ}

/-- Distinct ordered labels and a path component of their intersection. -/
abbrev StratumCell (_u : Z ⟶ X) : ℕ → Type
  | 0 => ZerothHomotopy (X.pt s)
  | n + 1 => Σ t : Fin (n + 1) ↪ ι, ZerothHomotopy ((D.stratum t).pt s)

/-- Restriction of an intersection to a subtuple, or the augmentation
to the ambient scheme when no label is selected. -/
def pullStratum (f : Fin m ↪ Fin n) : D.StratumCell s u n → D.StratumCell s u m := by
  match m, n with
  | 0, 0 => exact id
  | 0, _ + 1 =>
    exact fun ⟨t, x⟩ => componentMap s (D.stratumBase t ≫ u) x
  | _ + 1, 0 => exact Fin.elim0 (f 0)
  | _ + 1, _ + 1 =>
    exact fun ⟨t, x⟩ => ⟨f.trans t,
      componentMap s (D.forgetTo t (f.trans t) (Set.range_comp_subset_range f t)) x⟩

variable [IsLocallyNoetherian S]

/-- Include a tuple of distinct labels into the Čech power. -/
def strataIn (n : ℕ) : D.StratumCell s u n → (D.branches s u).Cell n := by
  cases n with
  | zero => exact id
  | succ n => exact fun ⟨t, x⟩ => D.stratumCells s u n ⟨t, x⟩

theorem strataIn_injective (n : ℕ) : Function.Injective (D.strataIn s u n) := by
  cases n with
  | zero => exact Function.injective_id
  | succ n =>
    rintro ⟨t, x⟩ ⟨t', y⟩ h
    have hr : (⟨t, x⟩ : Σ t : Fin (n + 1) → ι, ZerothHomotopy ((D.stratum t).pt s)) = ⟨t', y⟩ :=
      (D.stratumCells s u n).injective h
    have ht : t = t' := Function.Embedding.ext fun i => congrFun (congrArg Sigma.fst hr) i
    subst t'
    exact congrArg (Sigma.mk t) (eq_of_heq (Sigma.mk.inj hr).2)

theorem strataIn_pull (f : Fin m ↪ Fin n) (x : D.StratumCell s u n) :
    D.strataIn s u m (D.pullStratum s u f x) = (D.branches s u).pull f (D.strataIn s u n x) := by
  match m, n with
  | 0, 0 =>
    obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective (X := X.pt s) x
    change ZerothHomotopy.mk x = ZerothHomotopy.mk (SFT.Hom.an (𝟙 X) s x)
    rw [SFT.id_an]
    rfl
  | 0, n + 1 =>
    obtain ⟨t, x⟩ := x
    obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective x
    change ZerothHomotopy.mk ((D.stratumBase t ≫ u).an s x) =
      ZerothHomotopy.mk ((D.toLevel n t ≫ D.levelBase n ≫ u).an s x)
    rw [← Category.assoc, D.toLevel_base]
  | _ + 1, 0 => exact Fin.elim0 (f 0)
  | _ + 1, _ + 1 =>
    obtain ⟨t, x⟩ := x
    exact (D.stratumCells_pull s u t x f).symm

/-- The boundary complex of a finite closed cover with its chosen augmentation.
Its faces and permutations are induced by the actual maps between strata. -/
abbrev strata : Branches.{0} where
  Cell := D.StratumCell s u
  pull := D.pullStratum s u
  pull_refl := by
    intro n x
    apply D.strataIn_injective s u n
    rw [D.strataIn_pull, Branches.pull_refl]
  pull_trans := by
    intro l m n f g x
    apply D.strataIn_injective s u l
    rw [D.strataIn_pull, D.strataIn_pull, D.strataIn_pull, Branches.pull_trans]

/-- Inclusion of the distinct tuples as a subcomplex. -/
def strataInclusion : Branches.Hom (D.strata s u) (D.branches s u) where
  app := D.strataIn s u
  naturality := D.strataIn_pull s u

/-- Every omitted ordered cell vanishes in signed coinvariants. -/
theorem generator_eq_zero_of_not_strata (n : ℕ) (x : (D.branches s u).Cell n)
    (hx : x ∉ Set.range ((D.strataInclusion s u).app n)) :
    (D.branches s u).generator x = 0 := by
  cases n with
  | zero => exact (hx ⟨x, rfl⟩).elim
  | succ n =>
    obtain ⟨⟨t, x⟩, rfl⟩ := (D.stratumCells s u n).surjective x
    exact D.generator_eq_zero_of_repeat s u t x (fun ht => hx ⟨⟨⟨t, ht⟩, x⟩, rfl⟩)

/-- Signed chains can be computed on the actual intersection complex. -/
def strataIso : (D.strata s u).chains ≅ (D.branches s u).chains :=
  (D.strataInclusion s u).chainsIso (D.strataIn_injective s u) (D.generator_eq_zero_of_not_strata s u)

theorem strataIso_generator (x : (D.strata s u).Cell n) :
    (D.strataIso s u).hom.f n ((D.strata s u).generator x) =
      (D.branches s u).generator (D.strataIn s u n x) :=
  (D.strataInclusion s u).onChains_generator x

theorem finite_strata (n : ℕ) : Finite ((D.strata s u).Cell n) :=
  let := D.finite_cells s u n
  Finite.of_injective (D.strataIn s u n) (D.strataIn_injective s u n)

theorem finite_strata_chains (n : ℕ) : FiniteDimensional ℚ ((D.strata s u).chains.X n) :=
  let := D.finite_strata s u n
  Branches.finiteDimensional_chains (D.strata s u)

omit [IsLocallyNoetherian S] in
/-- No cells have more labels than the size of the cover. -/
theorem empty_strata (hn : Nat.card ι < n) : IsEmpty (D.StratumCell s u n) := by
  cases n with
  | zero => omega
  | succ n =>
    constructor
    rintro ⟨t, _⟩
    have hle := Nat.card_le_card_of_injective t t.injective
    rw [Nat.card_fin] at hle
    omega

/-- The differential deletes one label, maps the path component by the
restriction of intersections, and uses the sign of that position. -/
theorem boundary_stratum (t : Fin (n + 2) ↪ ι) (x : ZerothHomotopy ((D.stratum t).pt s)) :
    (D.strata s u).boundary (n + 1) ((D.strata s u).generator (n := n + 2) ⟨t, x⟩) =
      ∑ i : Fin (n + 2), Branches.faceSign i •
        (D.strata s u).generator (n := n + 1) ⟨i.succAboveEmb.trans t, componentMap s
          (D.forgetTo t (i.succAboveEmb.trans t) (Set.range_comp_subset_range i.succAboveEmb t)) x⟩ :=
  (D.strata s u).boundary_generator _

/-- The last differential is the usual augmentation over the ambient components. -/
theorem boundary_augmentation (t : Fin 1 ↪ ι) (x : ZerothHomotopy ((D.stratum t).pt s)) :
    (D.strata s u).boundary 0 ((D.strata s u).generator (n := 1) ⟨t, x⟩) =
      (D.strata s u).generator (n := 0) (componentMap s (D.stratumBase t ≫ u) x) :=
  (D.strata s u).boundary_vertex _

/-- On the complex of distinct labels no nonidentity permutation fixes a cell. -/
theorem relabel_free (σ : Equiv.Perm (Fin n)) (x : (D.strata s u).Cell n)
    (h : (D.strata s u).relabel σ x = x) : σ = 1 := by
  cases n with
  | zero => exact Subsingleton.elim _ _
  | succ n =>
    obtain ⟨t, x⟩ := x
    have ht : σ.symm.toEmbedding.trans t = t :=
      congrArg (fun b : Σ t : Fin (n + 1) ↪ ι, ZerothHomotopy ((D.stratum t).pt s) => b.1) h
    apply Equiv.ext
    intro i
    have h' : σ.symm (σ i) = σ i :=
      t.injective (congrArg (fun f : Fin (n + 1) ↪ ι => f (σ i)) ht)
    rw [Equiv.symm_apply_apply] at h'
    exact h'.symm

end StackMHS.Boundary.ClosedFamily
