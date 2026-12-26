module

public import StackMHS.Boundary.FamilyMap

/-!
# Labelled refinements and permutations of closed covers

A labelled map specifies the image of each closed piece. The pieces map
over the chosen morphism of unions, so all higher maps are uniquely
determined by the labels. This gives the ordinary formula for the induced
chain map on ordered intersections, including the case of a collapsed
tuple, which contributes zero.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open StackMHS.Weights.SimplicialTower StackMHS.Descent.CechBaseChange
open scoped Simplicial

namespace StackMHS.Boundary.ClosedFamily

variable {S : Scheme.{0}} {Z X Z' X' Z'' X'' : SFT S}
  {ι ι' ι'' : Type} [Finite ι] [Finite ι'] [Finite ι'']

/-- Data of a map of closed covers with a specified map on labels. -/
structure LabelMap (D : ClosedFamily Z ι) (D' : ClosedFamily Z' ι') (u : Z ⟶ X) (u' : Z' ⟶ X') where
  ambient : X ⟶ X'
  base : Z ⟶ Z'
  comm : base ≫ u' = u ≫ ambient
  label : ι → ι'
  piece : ∀ i, D.piece i ⟶ D'.piece (label i)
  over : ∀ i, piece i ≫ D'.inc (label i) = D.inc i ≫ base

namespace LabelMap

variable {D : ClosedFamily Z ι} {D' : ClosedFamily Z' ι'} {D'' : ClosedFamily Z'' ι''}
  {u : Z ⟶ X} {u' : Z' ⟶ X'} {u'' : Z'' ⟶ X''} (s : S.pt ℂ)
  (f : LabelMap D D' u u') (g : LabelMap D' D'' u' u'')

omit [Finite ι] [Finite ι'] in
@[ext] theorem ext {f f' : LabelMap D D' u u'} (ha : f.ambient = f'.ambient)
    (hb : f.base = f'.base) (hl : f.label = f'.label) : f = f' := by
  cases f with
  | mk a b e l p h =>
    cases f' with
    | mk a' b' e' l' p' h' =>
      dsimp only at ha hb hl
      subst a' b' l'
      have : p = p' := funext fun i => (cancel_mono (D'.inc (l i))).mp ((h i).trans (h' i).symm)
      subst p'
      rfl

def id (D : ClosedFamily Z ι) (u : Z ⟶ X) : LabelMap D D u u where
  ambient := 𝟙 _
  base := 𝟙 _
  comm := by simp
  label i := i
  piece _ := 𝟙 _
  over _ := by simp

def comp (g : LabelMap D' D'' u' u'') (f : LabelMap D D' u u') : LabelMap D D'' u u'' where
  ambient := f.ambient ≫ g.ambient
  base := f.base ≫ g.base
  comm := by rw [Category.assoc, g.comm, ← Category.assoc, f.comm, Category.assoc]
  label := g.label ∘ f.label
  piece i := f.piece i ≫ g.piece (f.label i)
  over i := by
    dsimp only [Function.comp_apply]
    rw [Category.assoc, g.over, ← Category.assoc, f.over, Category.assoc]

/-- The map of covers assembled by the coproduct universal property. -/
def toMap : Map D D' u u' where
  cover := Arrow.homMk (Sigma.desc fun i => f.piece i ≫ D'.summand (f.label i)) f.base (by
    apply Sigma.hom_ext
    intro i
    change Sigma.ι D.piece i ≫ _ ≫ D'.arrow.hom = D.summand i ≫ D.arrow.hom ≫ f.base
    rw [Sigma.ι_comp_desc_assoc, Category.assoc, D'.summand_arrow, f.over, ← Category.assoc, D.summand_arrow])
  ambient := f.ambient
  comm := f.comm

@[simp, reassoc] theorem toMap_summand (i : ι) :
    D.summand i ≫ f.toMap.cover.left = f.piece i ≫ D'.summand (f.label i) :=
  Sigma.ι_comp_desc (fun i => f.piece i ≫ D'.summand (f.label i)) i

@[simp] theorem toMap_id (D : ClosedFamily Z ι) (u : Z ⟶ X) :
    (id D u).toMap = Map.id D u := by
  apply Map.ext
  · ext1
    · apply Sigma.hom_ext
      intro i
      change D.summand i ≫ (id D u).toMap.cover.left = D.summand i ≫ 𝟙 _
      rw [toMap_summand, Category.comp_id]
      exact Category.id_comp _
    · rfl
  · rfl

@[simp] theorem toMap_comp : (g.comp f).toMap = g.toMap.comp f.toMap := by
  apply Map.ext
  · ext1
    · apply Sigma.hom_ext
      intro i
      change D.summand i ≫ (g.comp f).toMap.cover.left =
        D.summand i ≫ f.toMap.cover.left ≫ g.toMap.cover.left
      rw [toMap_summand, toMap_summand_assoc, toMap_summand]
      exact Category.assoc _ _ _
    · rfl
  · rfl

variable {n : ℕ}

/-- Map on ordered intersections induced by the piece maps. -/
def stratumMap (t : Fin (n + 1) → ι) :
    D.stratum t ⟶ D'.stratum (f.label ∘ t) :=
  D'.liftStratum (f.label ∘ t) (D.stratumBase t ≫ f.base)
    (fun i => D.stratumProj t i ≫ f.piece (t i)) (fun i => by
      dsimp only [Function.comp_apply]
      rw [Category.assoc, f.over, D.stratumProj_inc_assoc])

omit [Finite ι] [Finite ι'] in
@[reassoc] theorem stratumMap_base (t : Fin (n + 1) → ι) :
    f.stratumMap t ≫ D'.stratumBase (f.label ∘ t) = D.stratumBase t ≫ f.base :=
  D'.liftStratum_base ..

omit [Finite ι] [Finite ι'] in
@[reassoc] theorem stratumMap_proj (t : Fin (n + 1) → ι) (i : Fin (n + 1)) :
    f.stratumMap t ≫ D'.stratumProj (f.label ∘ t) i = D.stratumProj t i ≫ f.piece (t i) :=
  D'.liftStratum_proj ..

@[reassoc] theorem toLevel_stratumMap (t : Fin (n + 1) → ι) :
    D.toLevel n t ≫ f.toMap.levelMap n = f.stratumMap t ≫ D'.toLevel n (f.label ∘ t) := by
  apply hom_ext D'.arrow.hom (op ⦋n⦌)
  · change _ ≫ D'.levelBase n = _ ≫ D'.levelBase n
    rw [Category.assoc, f.toMap.levelMap_base, D.toLevel_base_assoc, Category.assoc,
      D'.toLevel_base, f.stratumMap_base]
    rfl
  · intro i
    change _ ≫ D'.coord n i = _ ≫ D'.coord n i
    rw [Category.assoc, f.toMap.levelMap_coord, D.toLevel_coord_assoc, f.toMap_summand,
      Category.assoc, D'.toLevel_coord, f.stratumMap_proj_assoc]
    rfl

variable [IsLocallyNoetherian S]

/-- Formula on ordered cells, including possible repetitions among the image labels. -/
theorem branches_apply (t : Fin (n + 1) → ι) (x : ZerothHomotopy ((D.stratum t).pt s)) :
    (f.toMap.branches s).app (n + 1) (D.stratumCells s u n ⟨t, x⟩) =
      D'.stratumCells s u' n ⟨f.label ∘ t, componentMap s (f.stratumMap t) x⟩ := by
  obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective x
  change ZerothHomotopy.mk ((D.toLevel n t ≫ f.toMap.levelMap n).an s x) = _
  rw [f.toLevel_stratumMap]
  rfl

theorem strataChains_include_apply (t : Fin (n + 1) ↪ ι)
    (x : ZerothHomotopy ((D.stratum t).pt s)) :
    (D'.strataIso s u').hom.f (n + 1) ((f.toMap.strataChains s).f (n + 1)
      ((D.strata s u).generator (n := n + 1) ⟨t, x⟩)) =
      (D'.branches s u').generator (D'.stratumCells s u' n
        ⟨f.label ∘ t, componentMap s (f.stratumMap t) x⟩) := by
  rw [← ModuleCat.comp_apply, ← HomologicalComplex.comp_f, f.toMap.strataChains_include,
    HomologicalComplex.comp_f, ModuleCat.comp_apply, D.strataIso_generator]
  change (f.toMap.branches s).onChains (n + 1) ((D.branches s u).generator
    (D.stratumCells s u n ⟨t, x⟩)) = _
  rw [Branches.Hom.onChains_generator, f.branches_apply]

/-- Formula on distinct strata whenever the image labels remain distinct. -/
theorem strataChains_apply (t : Fin (n + 1) ↪ ι) (x : ZerothHomotopy ((D.stratum t).pt s))
    (h : Function.Injective (f.label ∘ t)) :
    (f.toMap.strataChains s).f (n + 1) ((D.strata s u).generator (n := n + 1) ⟨t, x⟩) =
      (D'.strata s u').generator (n := n + 1)
        ⟨⟨f.label ∘ t, h⟩, componentMap s (f.stratumMap t) x⟩ := by
  apply (HomologicalComplex.Hom.isoApp (D'.strataIso s u') (n + 1)).toLinearEquiv.injective
  exact (f.strataChains_include_apply s t x).trans
    (D'.strataIso_generator s u' (n := n + 1) ⟨⟨f.label ∘ t, h⟩, componentMap s (f.stratumMap t) x⟩).symm

/-- Collapsing two or more labels annihilates the generator. -/
theorem strataChains_collapse (t : Fin (n + 1) ↪ ι) (x : ZerothHomotopy ((D.stratum t).pt s))
    (h : ¬ Function.Injective (f.label ∘ t)) :
    (f.toMap.strataChains s).f (n + 1) ((D.strata s u).generator (n := n + 1) ⟨t, x⟩) = 0 := by
  apply (HomologicalComplex.Hom.isoApp (D'.strataIso s u') (n + 1)).toLinearEquiv.injective
  rw [map_zero]
  exact (f.strataChains_include_apply s t x).trans (D'.generator_eq_zero_of_repeat s u' _ _ h)

end LabelMap

end StackMHS.Boundary.ClosedFamily
