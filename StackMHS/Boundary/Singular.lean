module

public import StackMHS.Boundary.Chains
public import StackMHS.Hodge.DegreeZero

/-!
# Alternating singular H⁰ on spaces of ordered branches

For a diagram of spaces indexed by finite sets and injections, evaluation
on path components identifies the alternating part of singular H⁰ with
alternating functions on the associated symmetric Δ-complex. We check this
for the signed differential made from actual pullbacks of singular classes,
including the augmentation. These identifications need no finiteness or
connectedness assumptions.

In applications the space of zero branches is the compactification, that
of one branch is the normalization of the boundary, and that of n branches
remembers an ordered n-tuple of distinct local branches. Constructing these
spaces for a geometric input and identifying the resulting row in its
spectral sequence are separate obligations.
-/

@[expose] public noncomputable section

open CategoryTheory Equiv OAI.NumberTheory.Transcendence.Betti

namespace StackMHS.Boundary

/-- A contravariant diagram of small spaces over finite sets and injections. -/
structure TopBranches where
  /-- The space of n ordered branches, with the augmentation at n = 0. -/
  Space : ℕ → Type
  [topology : ∀ n, TopologicalSpace (Space n)]
  /-- Forget the unselected branches and relabel the remaining ones. -/
  pull {m n : ℕ} : (Fin m ↪ Fin n) → C(Space n, Space m)
  pull_refl {n : ℕ} (x : Space n) : pull (Function.Embedding.refl _) x = x
  pull_trans {l m n : ℕ} (f : Fin l ↪ Fin m) (g : Fin m ↪ Fin n) (x : Space n) :
    pull f (pull g x) = pull (f.trans g) x

attribute [instance] TopBranches.topology

namespace TopBranches

open Branches

variable (X : TopBranches) {m n : ℕ}

/-- The associated symmetric Δ-complex of path components. -/
def components : Branches where
  Cell n := ZerothHomotopy (X.Space n)
  pull f := ZerothHomotopy.lift (fun x => ZerothHomotopy.mk (X.pull f x))
    (fun _ _ p => ZerothHomotopy.sound (p.map (X.pull f).continuous))
  pull_refl := ZerothHomotopy.rec fun x => congrArg ZerothHomotopy.mk (X.pull_refl x)
  pull_trans f g := ZerothHomotopy.rec fun x =>
    congrArg ZerothHomotopy.mk (X.pull_trans f g x)

/-- Component of a point of the space of ordered branches. -/
def component (x : X.Space n) : X.components.Cell n := ZerothHomotopy.mk x

@[simp] theorem pull_component (f : Fin m ↪ Fin n) (x : X.Space n) :
    X.components.pull f (X.component x) = X.component (X.pull f x) := rfl

/-- Evaluate an actual singular class on components. -/
def values (n : ℕ) : cohom ℚ (X.Space n) 0 ≃ₗ[ℚ] (X.components.Cell n → ℚ) :=
  valueLinearEquiv

@[simp] theorem values_component (a : cohom ℚ (X.Space n) 0) (x : X.Space n) :
    X.values n a (X.component x) = value x a := rfl

@[simp] theorem values_pull (f : Fin m ↪ Fin n) (a : cohom ℚ (X.Space m) 0)
    (x : X.components.Cell n) :
    X.values n (pullH ℚ (X.pull f) 0 a) x = X.values m a (X.components.pull f x) := by
  obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective x
  exact value_pull (X.pull f) a x

/-- The sign subspace, defined using pullback on rational singular H⁰. -/
def alternatingH0 (n : ℕ) : Submodule ℚ (cohom ℚ (X.Space n) 0) where
  carrier := {a | ∀ σ : Perm (Fin n),
    pullH ℚ (X.pull σ.symm.toEmbedding) 0 a = permSign σ • a}
  zero_mem' := by intro σ; simp
  add_mem' := by
    intro a b ha hb σ
    rw [map_add, ha σ, hb σ, smul_add]
  smul_mem' := by
    intro c a ha σ
    rw [map_smul, ha σ, smul_comm c]

theorem mem_alternatingH0 {a : cohom ℚ (X.Space n) 0} :
    a ∈ X.alternatingH0 n ↔ ∀ σ : Perm (Fin n),
      pullH ℚ (X.pull σ.symm.toEmbedding) 0 a = permSign σ • a := Iff.rfl

theorem mem_alternatingH0_iff {a : cohom ℚ (X.Space n) 0} :
    a ∈ X.alternatingH0 n ↔ X.values n a ∈ X.components.alternating n := by
  rw [mem_alternatingH0, Branches.mem_alternating]
  constructor
  · intro h σ x
    simpa only [Branches.relabel, values_pull, map_smul, Pi.smul_apply, smul_eq_mul] using
      congrFun (congrArg (X.values n) (h σ)) x
  · intro h σ
    apply (X.values n).injective
    funext x
    rw [values_pull, map_smul, Pi.smul_apply, smul_eq_mul]
    exact h σ x

/-- Singular evaluation restricted to the sign subspace. -/
def alternatingEquiv (n : ℕ) : X.alternatingH0 n ≃ₗ[ℚ] X.components.alternating n where
  toFun a := ⟨X.values n a.val, X.mem_alternatingH0_iff.mp a.property⟩
  invFun b := ⟨(X.values n).symm b.val, X.mem_alternatingH0_iff.mpr (by
    rw [LinearEquiv.apply_symm_apply]
    exact b.property)⟩
  left_inv a := Subtype.ext ((X.values n).symm_apply_apply a.val)
  right_inv b := Subtype.ext ((X.values n).apply_symm_apply b.val)
  map_add' a b := Subtype.ext (map_add (X.values n) a.val b.val)
  map_smul' c a := Subtype.ext (map_smul (X.values n) c a.val)

@[simp] theorem alternatingEquiv_apply (a : X.alternatingH0 n) (x : X.components.Cell n) :
    (X.alternatingEquiv n a).val x = X.values n a.val x := rfl

/-- The augmented differential before restriction to alternating classes. -/
def faceSum (n : ℕ) :
    cohom ℚ (X.Space n) 0 →ₗ[ℚ] cohom ℚ (X.Space (n + 1)) 0 :=
  ∑ i : Fin (n + 1), faceSign i • pullH ℚ (X.pull i.succAboveEmb) 0

theorem values_faceSum (a : cohom ℚ (X.Space n) 0) (x : X.components.Cell (n + 1)) :
    X.values (n + 1) (X.faceSum n a) x =
      ∑ i : Fin (n + 1), faceSign i * X.values n a (X.components.face i x) := by
  simp only [faceSum, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
    Finset.sum_apply, Pi.smul_apply, values_pull, smul_eq_mul, Branches.face]

theorem values_faceSum_alternating (a : X.alternatingH0 n) :
    X.values (n + 1) (X.faceSum n a.val) =
      (X.components.coboundary n (X.alternatingEquiv n a)).val := by
  funext x
  simp only [values_faceSum, Branches.coboundary_apply, alternatingEquiv_apply]

theorem faceSum_mem (a : X.alternatingH0 n) :
    X.faceSum n a.val ∈ X.alternatingH0 (n + 1) := by
  rw [mem_alternatingH0_iff, values_faceSum_alternating]
  exact Subtype.property _

/-- The actual alternating sum of the pullbacks along all face maps. -/
def differential (n : ℕ) : X.alternatingH0 n →ₗ[ℚ] X.alternatingH0 (n + 1) :=
  ((X.faceSum n).domRestrict (X.alternatingH0 n)).codRestrict _ X.faceSum_mem

theorem differential_apply (a : X.alternatingH0 n) :
    (X.differential n a).val =
      ∑ i : Fin (n + 1), faceSign i • pullH ℚ (X.pull i.succAboveEmb) 0 a.val := by
  change X.faceSum n a.val = _
  simp only [faceSum, LinearMap.sum_apply, LinearMap.smul_apply]

@[simp] theorem alternatingEquiv_differential (a : X.alternatingH0 n) :
    X.alternatingEquiv (n + 1) (X.differential n a) =
      X.components.coboundary n (X.alternatingEquiv n a) :=
  Subtype.ext (X.values_faceSum_alternating a)

theorem differential_sq (n : ℕ) :
    (X.differential (n + 1)).comp (X.differential n) = 0 := by
  apply LinearMap.ext
  intro a
  apply (X.alternatingEquiv (n + 2)).injective
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, alternatingEquiv_differential, map_zero]
  exact DFunLike.congr_fun (X.components.coboundary_sq n) (X.alternatingEquiv n a)

/-- The augmented cochain complex of alternating singular H⁰ classes. -/
abbrev singularCochains : CochainComplex (ModuleCat.{0} ℚ) ℕ :=
  CochainComplex.of (fun n => ModuleCat.of ℚ (X.alternatingH0 n))
    (fun n => ModuleCat.ofHom (X.differential n)) (fun n => ModuleCat.hom_ext (X.differential_sq n))

@[simp] theorem singularCochains_d (n : ℕ) :
    X.singularCochains.d n (n + 1) = ModuleCat.ofHom (X.differential n) :=
  CochainComplex.of_d (fun i => ModuleCat.of ℚ (X.alternatingH0 i))
    (fun i => ModuleCat.ofHom (X.differential i)) n

/-- Singular evaluation identifies the entire bottom complex with the
alternating cochains of path components. -/
def componentIso : X.singularCochains ≅ X.components.cochains :=
  HomologicalComplex.Hom.isoOfComponents (fun n => (X.alternatingEquiv n).toModuleIso) (by
    intro n m h
    change n + 1 = m at h
    subst m
    rw [singularCochains_d, Branches.cochains_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    exact (X.alternatingEquiv_differential a).symm)

/-- Signed cellular chains dualize to the alternating singular row. -/
def dualIso : dualComplex X.components.chains ≅ X.singularCochains :=
  X.components.dualIso ≪≫ X.componentIso.symm

/-- A continuous family commuting with every restriction and permutation. -/
@[ext]
structure Hom (X Y : TopBranches) where
  app (n : ℕ) : C(X.Space n, Y.Space n)
  naturality {m n : ℕ} (f : Fin m ↪ Fin n) (x : X.Space n) :
    app m (X.pull f x) = Y.pull f (app n x)

namespace Hom

variable {X Y Z : TopBranches} (f : Hom X Y)

def id (X : TopBranches) : Hom X X where
  app _ := ContinuousMap.id _
  naturality _ _ := rfl

def comp (g : Hom Y Z) (f : Hom X Y) : Hom X Z where
  app n := (g.app n).comp (f.app n)
  naturality i x := by simp only [ContinuousMap.comp_apply, f.naturality, g.naturality]

/-- The map of symmetric Δ-complexes induced by continuous maps. -/
def onComponents : Branches.Hom X.components Y.components where
  app n := ZerothHomotopy.lift (fun x => Y.component (f.app n x))
    (fun _ _ p => ZerothHomotopy.sound (p.map (f.app n).continuous))
  naturality i := ZerothHomotopy.rec fun x => congrArg Y.component (f.naturality i x)

@[simp] theorem onComponents_apply (x : X.Space n) :
    f.onComponents.app n (X.component x) = Y.component (f.app n x) := rfl

@[simp] theorem onComponents_id (X : TopBranches) :
    (id X).onComponents = Branches.Hom.id X.components := by
  apply Branches.Hom.ext
  funext n x
  obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective x
  rfl

@[simp] theorem onComponents_comp (g : Hom Y Z) :
    (g.comp f).onComponents = g.onComponents.comp f.onComponents := by
  apply Branches.Hom.ext
  funext n x
  obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective x
  rfl

theorem values_pullH (a : cohom ℚ (Y.Space n) 0) (x : X.components.Cell n) :
    X.values n (pullH ℚ (f.app n) 0 a) x = Y.values n a (f.onComponents.app n x) := by
  obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective x
  exact value_pull (f.app n) a x

/-- Actual singular pullback restricted to alternating classes. -/
def onAlternatingH0 (n : ℕ) : Y.alternatingH0 n →ₗ[ℚ] X.alternatingH0 n :=
  ((pullH ℚ (f.app n) 0).domRestrict (Y.alternatingH0 n)).codRestrict _ (by
    intro a
    apply X.mem_alternatingH0_iff.mpr
    convert (f.onComponents.onAlternating n (Y.alternatingEquiv n a)).property using 1
    exact funext (f.values_pullH a.val))

@[simp] theorem onAlternatingH0_apply (a : Y.alternatingH0 n) :
    (f.onAlternatingH0 n a).val = pullH ℚ (f.app n) 0 a.val := rfl

@[simp] theorem alternatingEquiv_naturality (a : Y.alternatingH0 n) :
    X.alternatingEquiv n (f.onAlternatingH0 n a) =
      f.onComponents.onAlternating n (Y.alternatingEquiv n a) :=
  Subtype.ext (funext (f.values_pullH a.val))

theorem differential_comm (n : ℕ) :
    (X.differential n).comp (f.onAlternatingH0 n) =
      (f.onAlternatingH0 (n + 1)).comp (Y.differential n) := by
  apply LinearMap.ext
  intro a
  apply (X.alternatingEquiv (n + 1)).injective
  simp only [LinearMap.comp_apply, alternatingEquiv_naturality, alternatingEquiv_differential]
  exact DFunLike.congr_fun (f.onComponents.coboundary_comm n) (Y.alternatingEquiv n a)

/-- Pullback of the alternating H⁰ cochain complex. -/
def cochainsMap : Y.singularCochains ⟶ X.singularCochains :=
  CochainComplex.ofHom (fun n => ModuleCat.ofHom (f.onAlternatingH0 n)) (by
    intro n
    rw [singularCochains_d, singularCochains_d]
    exact ModuleCat.hom_ext (f.differential_comm n))

@[reassoc]
theorem componentIso_naturality :
    f.cochainsMap ≫ X.componentIso.hom =
      Y.componentIso.hom ≫ f.onComponents.cochainsMap := by
  apply HomologicalComplex.hom_ext
  intro n
  exact ModuleCat.hom_ext (LinearMap.ext fun a => f.alternatingEquiv_naturality (n := n) a)

@[simp] theorem cochainsMap_id (X : TopBranches) :
    (id X).cochainsMap = 𝟙 X.singularCochains := by
  apply (cancel_mono X.componentIso.hom).mp
  rw [componentIso_naturality, onComponents_id, Branches.Hom.cochainsMap_id,
    Category.id_comp, Category.comp_id]

@[simp] theorem cochainsMap_comp (g : Hom Y Z) :
    (g.comp f).cochainsMap = g.cochainsMap ≫ f.cochainsMap := by
  apply (cancel_mono X.componentIso.hom).mp
  rw [componentIso_naturality, onComponents_comp, Branches.Hom.cochainsMap_comp,
    Category.assoc, componentIso_naturality, componentIso_naturality_assoc]

@[reassoc]
theorem dualIso_naturality :
    dualComplexMap f.onComponents.chainsMap ≫ X.dualIso.hom = Y.dualIso.hom ≫ f.cochainsMap := by
  apply (cancel_mono X.componentIso.hom).mp
  simp only [dualIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    componentIso_naturality, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  exact f.onComponents.dualIso_naturality

end Hom

section Augmentation

theorem alternatingH0_eq_top (hn : n ≤ 1) : X.alternatingH0 n = ⊤ := by
  apply top_unique
  intro a _
  rw [mem_alternatingH0_iff, X.components.alternating_eq_top hn]
  exact Submodule.mem_top

/-- In the two lowest degrees every class is alternating. -/
def lowClass (hn : n ≤ 1) (a : cohom ℚ (X.Space n) 0) : X.alternatingH0 n :=
  ⟨a, by rw [X.alternatingH0_eq_top hn]; exact Submodule.mem_top⟩

/-- The differential at the augmentation is restriction with sign +1. -/
theorem differential_zero (a : cohom ℚ (X.Space 0) 0) :
    (X.differential 0 (X.lowClass (by decide) a)).val =
      pullH ℚ (X.pull (0 : Fin 1).succAboveEmb) 0 a := by
  simp [differential_apply, faceSign, lowClass]

/-- In particular a constant maps to the same constant, even with disconnected
one-branch space. -/
theorem differential_constClass (c : ℚ) :
    X.differential 0 (X.lowClass (by decide) (constClass (X.Space 0) c)) =
      X.lowClass le_rfl (constClass (X.Space 1) c) := by
  apply Subtype.ext
  rw [differential_zero, pullH_constClass]
  rfl

/-- The first two face maps contribute with signs + and − respectively. -/
theorem differential_one (a : cohom ℚ (X.Space 1) 0) :
    (X.differential 1 (X.lowClass le_rfl a)).val =
      pullH ℚ (X.pull (0 : Fin 2).succAboveEmb) 0 a -
      pullH ℚ (X.pull (1 : Fin 2).succAboveEmb) 0 a := by
  simp [differential_apply, Fin.sum_univ_two, faceSign, lowClass, sub_eq_add_neg]

/-- A path taking a point to an odd permutation of its ordering already forces
the value of every alternating singular class there to be zero. -/
theorem value_eq_zero_of_odd {σ : Perm (Fin n)} {x : X.Space n}
    (hσ : permSign σ = -1) (hx : Joined (X.pull σ.symm.toEmbedding x) x)
    (a : X.alternatingH0 n) : value x a.val = 0 :=
  X.components.alternating_eq_zero_of_odd (x := X.component x)
    hσ (ZerothHomotopy.sound hx.some) (X.alternatingEquiv n a)

end Augmentation

section Hodge

open scoped StackMHS.Betti

variable [Finite (ZerothHomotopy (X.Space n))]

/-- The alternating classes form a space of type (0,0). -/
def h0 (X : TopBranches) (n : ℕ) [Finite (ZerothHomotopy (X.Space n))] :
    MHS (X.alternatingH0 n) := MHS.tateSpace _ 0

theorem h0_pure : (X.h0 n).IsPure 0 :=
  MHS.isPure_tateSpace _ 0

/-- Inclusion into the type (0,0) structure on singular H⁰. -/
def inclusion : MHS.Hom (X.h0 n) (Betti.h0 (X.Space n)) :=
  MHS.tateMap 0 (X.alternatingH0 n).subtype

variable [Finite (ZerothHomotopy (X.Space (n + 1)))]

/-- The differential as a morphism of mixed Hodge structures. -/
def differentialH0 : MHS.Hom (X.h0 n) (X.h0 (n + 1)) :=
  MHS.tateMap 0 (X.differential n)

/-- On the full H⁰ spaces, the differential is computed by the signed sum
of the degree-zero pullbacks of mixed Hodge structures. -/
theorem inclusion_differentialH0 :
    (X.inclusion.comp (X.differentialH0 (n := n))).toLinearMap =
      (∑ i : Fin (n + 1), faceSign i •
        (Betti.pullH0 (X.pull i.succAboveEmb)).toLinearMap).comp X.inclusion.toLinearMap := rfl

end Hodge

end TopBranches

end StackMHS.Boundary
