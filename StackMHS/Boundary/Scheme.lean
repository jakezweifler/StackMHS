module

public import StackMHS.Boundary.Row
public import StackMHS.Boundary.Singular
public import StackMHS.Hodge.SchemeZero

/-!
# The signed H⁰ row for schemes

A diagram of separated finite-type schemes of ordered branches gives a
complex of actual mixed Hodge structures via degree-zero Betti cohomology
of single cells. Its rational realization is identified with the alternating
singular cohomology row of the fibers of complex points, hence also with
the cochains of their path components. The maps are the actual pullbacks,
including the augmentation.

The construction takes the whole diagram as input. It does not assume a
spectral sequence or any comparison with one.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace StackMHS.Boundary

/-- A contravariant diagram of separated finite-type schemes over S on the
category of finite sets and injections, including the empty set. -/
structure SFTBranches (S : Scheme.{0}) where
  /-- The scheme of ordered n-tuples of distinct branches in applications. -/
  level : ℕ → SFT S
  pull {m n : ℕ} : (Fin m ↪ Fin n) → (level n ⟶ level m)
  pull_refl (n : ℕ) : pull (Function.Embedding.refl (Fin n)) = 𝟙 (level n)
  pull_trans {l m n : ℕ} (f : Fin l ↪ Fin m) (g : Fin m ↪ Fin n) :
    pull g ≫ pull f = pull (f.trans g)

namespace SFTBranches

open Branches

variable {S : Scheme.{0}} (X : SFTBranches S) (s : S.pt ℂ) {m n : ℕ}

/-- Fibers of complex points and their continuous maps. -/
def an : TopBranches where
  Space n := (X.level n).pt s
  topology _ := inferInstance
  pull f := (X.pull f).an s
  pull_refl x := by rw [X.pull_refl, SFT.id_an]; rfl
  pull_trans f g x := by
    change ((X.pull f).an s).comp ((X.pull g).an s) x = _
    rw [← SFT.comp_an, X.pull_trans]

/-- Every space of ordered branches has finitely many path components. -/
theorem finite_components (n : ℕ) : Finite ((X.an s).components.Cell n) :=
  Betti.finitePathComponents s (X.level n)

/-- Apply any contravariant mixed Hodge realization on SFT schemes. -/
def row (F : (SFT S)ᵒᵖ ⥤ MHSCat.{0}) : BranchRow.{0} where
  obj n := F.obj (op (X.level n))
  map f := MHSCat.hom (F.map (X.pull f).op)
  map_refl x := by rw [X.pull_refl, op_id, F.map_id]; rfl
  map_trans f g x := by
    rw [← X.pull_trans, op_comp, F.map_comp]
    rfl

/-- The type (0,0) Betti functor evaluated on the single cells. -/
def h0Functor : (SFT S)ᵒᵖ ⥤ MHSCat.{0} where
  obj A := MHSCat.of (Betti.singleH0 s A.unop)
  map f := MHSCat.ofHom (Betti.singlePullH0 s f.unop)
  map_id A := by
    apply MHSCat.hom_ext
    change Cell.pullB s ℚ 0 (Cell.singleMap (𝟙 A.unop)) = LinearMap.id
    rw [Cell.singleMap_id]
    exact Cell.pullS_id (SFT.anFunctor s) ℚ 0
  map_comp f g := by
    apply MHSCat.hom_ext
    change Cell.pullB s ℚ 0 (Cell.singleMap (g.unop ≫ f.unop)) =
      (Cell.pullB s ℚ 0 (Cell.singleMap g.unop)).comp
        (Cell.pullB s ℚ 0 (Cell.singleMap f.unop))
    rw [Cell.singleMap_comp]
    exact Cell.pullS_comp (SFT.anFunctor s) ℚ 0 _ _

/-- Degree-zero single-cell cohomology and all its restriction maps. -/
abbrev h0Row := X.row (h0Functor s)

theorem h0Row_pure (n : ℕ) : ((X.h0Row s).term n).str.IsPure 0 :=
  (X.h0Row s).term_pure (Betti.singleH0_pure s (X.level n))

theorem h0Row_homology_pure (n : ℕ) :
    ((X.h0Row s).cochains.homology n).str.IsPure 0 :=
  (X.h0Row s).homology_pure (Betti.singleH0_pure s (X.level n))

/-- The single-cell comparison applied before taking the sign subspace. -/
abbrev compare (n : ℕ) :
    (X.h0Row s).obj n ≃ₗ[ℚ] Betti.cohom ℚ ((X.an s).Space n) 0 :=
  Cell.singleB s ℚ 0 (X.level n)

theorem compare_map (f : Fin m ↪ Fin n) (a : (X.h0Row s).obj m) :
    X.compare s n ((X.h0Row s).map f a) =
      Betti.pullH ℚ ((X.an s).pull f) 0 (X.compare s m a) :=
  Cell.singleB_pullB s ℚ 0 (X.pull f) a

theorem mem_alternating_iff {a : (X.h0Row s).obj n} :
    a ∈ (X.h0Row s).alternating n ↔ X.compare s n a ∈ (X.an s).alternatingH0 n := by
  rw [BranchRow.mem_alternating, TopBranches.mem_alternatingH0]
  apply forall_congr'
  intro σ
  rw [← (X.compare s n).injective.eq_iff, BranchRow.relabel, compare_map, map_smul]

/-- The single-cell comparison on the alternating subspaces. -/
def alternatingEquiv (n : ℕ) :
    (X.h0Row s).alternating n ≃ₗ[ℚ] (X.an s).alternatingH0 n where
  toFun a := ⟨X.compare s n a.val, (X.mem_alternating_iff s).mp a.property⟩
  invFun b := ⟨(X.compare s n).symm b.val, (X.mem_alternating_iff s).mpr (by
    rw [LinearEquiv.apply_symm_apply]
    exact b.property)⟩
  left_inv a := Subtype.ext ((X.compare s n).symm_apply_apply a.val)
  right_inv b := Subtype.ext ((X.compare s n).apply_symm_apply b.val)
  map_add' a b := Subtype.ext (map_add (X.compare s n) a.val b.val)
  map_smul' c a := Subtype.ext (map_smul (X.compare s n) c a.val)

@[simp] theorem alternatingEquiv_apply (a : (X.h0Row s).alternating n) :
    (X.alternatingEquiv s n a).val = X.compare s n a.val := rfl

theorem alternatingEquiv_differential (a : (X.h0Row s).alternating n) :
    X.alternatingEquiv s (n + 1) ((X.h0Row s).differential n a) =
      (X.an s).differential n (X.alternatingEquiv s n a) := by
  apply Subtype.ext
  change X.compare s _ ((X.h0Row s).faceSum n a.val) = _
  simp only [BranchRow.faceSum_apply, map_sum, map_smul, compare_map, TopBranches.differential_apply,
    alternatingEquiv_apply]

section Comparison

open scoped StackMHS.Betti

local instance finitePathComponents (n : ℕ) : Finite (ZerothHomotopy ((X.an s).Space n)) :=
  X.finite_components s n

/-- The inverse comparison preserves the induced filtrations on alternating
classes by the subobject universal property. -/
def fromSingular (n : ℕ) :
    MHS.Hom ((X.an s).h0 n) ((X.h0Row s).term n).str :=
  (MHS.tateMap 0 (((X.h0Row s).alternating n).subtype.comp
    (X.alternatingEquiv s n).symm.toLinearMap)).liftSub ((X.h0Row s).isSub n) (by
      rintro _ ⟨x, rfl⟩
      exact ((X.alternatingEquiv s n).symm x).property)

theorem fromSingular_apply (a : (X.an s).alternatingH0 n) :
    X.fromSingular s n a = (X.alternatingEquiv s n).symm a := rfl

/-- Degreewise comparison with the actual type (0,0) singular structure. -/
def h0Iso (n : ℕ) : (X.h0Row s).term n ≅ MHSCat.of ((X.an s).h0 n) where
  hom := MHSCat.ofHom ((X.fromSingular s n).inverse (X.alternatingEquiv s n).symm.bijective)
  inv := MHSCat.ofHom (X.fromSingular s n)
  hom_inv_id := (X.fromSingular s n).comp_inverse _
  inv_hom_id := (X.fromSingular s n).inverse_comp _

@[simp] theorem h0Iso_apply (a : (X.h0Row s).alternating n) :
    MHSCat.hom (X.h0Iso s n).hom a = X.alternatingEquiv s n a := by
  apply (X.alternatingEquiv s n).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  exact DFunLike.congr_fun
    ((X.fromSingular s n).comp_inverse (X.alternatingEquiv s n).symm.bijective) a

theorem h0Iso_comm (n : ℕ) :
    (X.h0Row s).cochains.d n (n + 1) ≫ (X.h0Iso s (n + 1)).hom =
      (X.h0Iso s n).hom ≫ MHSCat.ofHom ((X.an s).differentialH0 (n := n)) := by
  rw [BranchRow.cochains_d]
  apply MHSCat.hom_ext
  apply LinearMap.ext
  intro a
  change MHSCat.hom (X.h0Iso s (n + 1)).hom ((X.h0Row s).differential n a) =
    (X.an s).differential n (MHSCat.hom (X.h0Iso s n).hom a)
  rw [h0Iso_apply, h0Iso_apply, alternatingEquiv_differential]

end Comparison

/-- The rational complex underlying the signed single-cell row. -/
abbrev h0Cochains : CochainComplex (ModuleCat.{0} ℚ) ℕ :=
  (MHSCat.forget.mapHomologicalComplex _).obj (X.h0Row s).cochains

@[simp] theorem h0Cochains_d (n : ℕ) :
    (X.h0Cochains s).d n (n + 1) = ModuleCat.ofHom ((X.h0Row s).differential n).toLinearMap := by
  change MHSCat.forget.map ((X.h0Row s).cochains.d n (n + 1)) = _
  rw [BranchRow.cochains_d]
  rfl

/-- The signed cellular Betti and singular complexes agree, beginning with
the ordinary restriction to the one-branch space at the augmentation. -/
def singularIso : X.h0Cochains s ≅ (X.an s).singularCochains :=
  HomologicalComplex.Hom.isoOfComponents (fun n => (X.alternatingEquiv s n).toModuleIso) (by
    intro n m h
    change n + 1 = m at h
    subst m
    rw [h0Cochains_d, TopBranches.singularCochains_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    exact (X.alternatingEquiv_differential s a).symm)

/-- The signed rational Betti row is the dual of the augmented chain complex
on components of the branch schemes. -/
def dualIso : dualComplex (X.an s).components.chains ≅ X.h0Cochains s :=
  (X.an s).dualIso ≪≫ (X.singularIso s).symm

/-- The cochain associated to a Betti class is its value on the corresponding
point of the analytic fiber. -/
theorem dualIso_generator (a : (X.h0Row s).alternating n) (x : (X.level n).pt s) :
    (((X.dualIso s).inv.f n) a : Module.Dual ℚ ((X.an s).components.Chains n))
        ((X.an s).components.generator ((X.an s).component x)) =
      Betti.value x (Cell.singleB s ℚ 0 (X.level n) a.val) := by
  change ((X.an s).components.dualChainsEquiv n).symm
    ((X.an s).alternatingEquiv n (X.alternatingEquiv s n a))
    ((X.an s).components.generator ((X.an s).component x)) = _
  rw [dualChainsEquiv_symm_generator]
  rfl

/-- Maps preserving the diagrams of ordered branches. -/
@[ext]
structure Hom (X Y : SFTBranches S) where
  app (n : ℕ) : X.level n ⟶ Y.level n
  naturality {m n : ℕ} (f : Fin m ↪ Fin n) :
    X.pull f ≫ app m = app n ≫ Y.pull f

namespace Hom

variable {X Y Z : SFTBranches S} (f : Hom X Y)

def id (X : SFTBranches S) : Hom X X where
  app _ := 𝟙 _
  naturality _ := by simp

def comp (g : Hom Y Z) (f : Hom X Y) : Hom X Z where
  app n := f.app n ≫ g.app n
  naturality i := by rw [← Category.assoc, f.naturality, Category.assoc, g.naturality, Category.assoc]

/-- The induced continuous maps of analytic fibers. -/
def an (f : Hom X Y) (s : S.pt ℂ) : TopBranches.Hom (X.an s) (Y.an s) where
  app n := (f.app n).an s
  naturality i x :=
    DFunLike.congr_fun (SFT.an_comm s (f.naturality i)) x

/-- The induced pullback on ordered cohomology groups in any realization. -/
def rowMap (F : (SFT S)ᵒᵖ ⥤ MHSCat.{0}) : BranchRow.Hom (Y.row F) (X.row F) where
  app n := MHSCat.hom (F.map (f.app n).op)
  naturality i x := by
    have h := congrArg (fun k => F.map k.op) (f.naturality i)
    simp only [op_comp, F.map_comp] at h
    exact DFunLike.congr_fun (congrArg MHSCat.hom h.symm) x

@[simp] theorem rowMap_id (F : (SFT S)ᵒᵖ ⥤ MHSCat.{0}) :
    (id X).rowMap F = BranchRow.Hom.id (X.row F) := by
  apply BranchRow.Hom.ext
  funext n
  change MHSCat.hom (F.map (𝟙 (X.level n)).op) = _
  rw [op_id, F.map_id]
  rfl

@[simp] theorem rowMap_comp (g : Hom Y Z) (F : (SFT S)ᵒᵖ ⥤ MHSCat.{0}) :
    (g.comp f).rowMap F = (f.rowMap F).comp (g.rowMap F) := by
  apply BranchRow.Hom.ext
  funext n
  change MHSCat.hom (F.map (f.app n ≫ g.app n).op) = _
  rw [op_comp, F.map_comp]
  rfl

/-- Rational realization of pullback on the signed H⁰ row. -/
abbrev h0Map (f : Hom X Y) (s : S.pt ℂ) : Y.h0Cochains s ⟶ X.h0Cochains s :=
  (MHSCat.forget.mapHomologicalComplex _).map (f.rowMap (h0Functor s)).cochainsMap

@[reassoc]
theorem singularIso_naturality :
    f.h0Map s ≫ (X.singularIso s).hom =
      (Y.singularIso s).hom ≫ (f.an s).cochainsMap := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  apply Subtype.ext
  exact Cell.singleB_pullB s ℚ 0 (f.app n) a.val

/-- The evaluation isomorphism is natural with respect to scheme maps. -/
@[reassoc]
theorem dualIso_naturality :
    dualComplexMap (f.an s).onComponents.chainsMap ≫ (X.dualIso s).hom =
      (Y.dualIso s).hom ≫ f.h0Map s := by
  apply (cancel_mono (X.singularIso s).hom).mp
  simp only [dualIso, Iso.trans_hom, Iso.symm_hom, Category.assoc, singularIso_naturality,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  exact (f.an s).dualIso_naturality

end Hom

end SFTBranches

end StackMHS.Boundary
