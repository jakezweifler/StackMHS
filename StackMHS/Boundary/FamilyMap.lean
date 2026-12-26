module

public import StackMHS.Boundary.CechAugmented
public import StackMHS.Boundary.Distinct

/-!
# Functoriality of the signed intersection complex

A map of covers is a square of their coproduct arrows together with an
ambient map. This allows refinements, permutations and even maps which
send distinct labels to the same label. In the last case a repeated image
vanishes in signed chains.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open StackMHS.Descent.CechBaseChange StackMHS.Weights.SimplicialTower
open scoped Simplicial

universe v

namespace StackMHS.Boundary

namespace Branches.Hom

variable {B D : Branches.{v}} (f : Hom B D)

/-- Pullback on ordinary cochains before taking the signed part. -/
def ordinaryMap : D.ordinary ⟶ B.ordinary :=
  CochainComplex.ofHom (fun n => ModuleCat.ofHom (LinearMap.funLeft ℚ ℚ (f.app n))) (by
    intro n
    rw [ordinary_d, ordinary_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    funext x
    change B.d n (a ∘ f.app n) x = D.d n a (f.app (n + 1) x)
    simp only [d_apply, Function.comp_apply, app_face])

@[reassoc] theorem ordinaryMap_inclusion :
    f.cochainsMap ≫ B.inclusion = D.inclusion ≫ f.ordinaryMap := by
  apply HomologicalComplex.hom_ext
  intro n
  rfl

@[reassoc] theorem ordinaryMap_dual :
    dualComplexMap f.chainsMap ≫ B.dualIso.hom ≫ B.inclusion =
      (D.dualIso.hom ≫ D.inclusion) ≫ f.ordinaryMap := by
  rw [← Category.assoc, f.dualIso_naturality, Category.assoc, f.ordinaryMap_inclusion,
    Category.assoc]

end Branches.Hom

namespace ClosedFamily

variable {S : Scheme.{0}} {Z X Z' X' Z'' X'' : SFT S}
  {ι ι' ι'' : Type} [Finite ι] [Finite ι'] [Finite ι'']

/-- A square of closed cover arrows over a map of the ambient pairs. -/
@[ext] structure Map (D : ClosedFamily Z ι) (D' : ClosedFamily Z' ι') (u : Z ⟶ X) (u' : Z' ⟶ X') where
  cover : D.arrow ⟶ D'.arrow
  ambient : X ⟶ X'
  comm : cover.right ≫ u' = u ≫ ambient

namespace Map

variable {D : ClosedFamily Z ι} {D' : ClosedFamily Z' ι'} {D'' : ClosedFamily Z'' ι''}
  {u : Z ⟶ X} {u' : Z' ⟶ X'} {u'' : Z'' ⟶ X''} (s : S.pt ℂ)
  (f : Map D D' u u') (g : Map D' D'' u' u'')

def id (D : ClosedFamily Z ι) (u : Z ⟶ X) : Map D D u u :=
  ⟨𝟙 _, 𝟙 _, by change 𝟙 Z ≫ u = u ≫ 𝟙 X; simp⟩

def comp (g : Map D' D'' u' u'') (f : Map D D' u u') : Map D D'' u u'' where
  cover := f.cover ≫ g.cover
  ambient := f.ambient ≫ g.ambient
  comm := by
    change (f.cover.right ≫ g.cover.right) ≫ u'' = _
    rw [Category.assoc, g.comm, ← Category.assoc, f.comm, Category.assoc]

/-- A map of covers acts in every Čech degree. -/
abbrev levelMap (n : ℕ) : D.level n ⟶ D'.level n :=
  (Arrow.mapCechNerve f.cover).app (op ⦋n⦌)

@[reassoc] theorem levelMap_base (n : ℕ) :
    f.levelMap n ≫ D'.levelBase n = D.levelBase n ≫ f.cover.right :=
  WidePullback.lift_base ..

@[reassoc] theorem levelMap_coord (n : ℕ) (i : Fin (n + 1)) :
    f.levelMap n ≫ D'.coord n i = D.coord n i ≫ f.cover.left :=
  WidePullback.lift_π ..

@[reassoc] theorem reindex_natural {m n : ℕ} (a : Fin (m + 1) → Fin (n + 1)) :
    D.reindex a ≫ f.levelMap m = f.levelMap n ≫ D'.reindex a := by
  apply hom_ext D'.arrow.hom (op ⦋m⦌)
  · change _ ≫ D'.levelBase m = _ ≫ D'.levelBase m
    rw [Category.assoc, f.levelMap_base, D.reindex_base_assoc, Category.assoc, D'.reindex_base,
      f.levelMap_base]
  · intro i
    change _ ≫ D'.coord m i = _ ≫ D'.coord m i
    rw [Category.assoc, f.levelMap_coord, D.reindex_coord_assoc, Category.assoc, D'.reindex_coord,
      f.levelMap_coord]

/-- Maps in all augmented degrees. -/
def ordered (n : ℕ) : D.ordered u n ⟶ D'.ordered u' n := by
  cases n with
  | zero => exact f.ambient
  | succ n => exact f.levelMap n

theorem ordered_natural {m n : ℕ} (a : Fin m → Fin n) :
    D.orderedMap u a ≫ f.ordered m = f.ordered n ≫ D'.orderedMap u' a := by
  match m, n with
  | 0, 0 => exact (Category.id_comp f.ambient).trans (Category.comp_id f.ambient).symm
  | 0, n + 1 =>
    change (D.levelBase n ≫ u) ≫ f.ambient = f.levelMap n ≫ D'.levelBase n ≫ u'
    rw [Category.assoc, ← f.comm, f.levelMap_base_assoc]
  | _ + 1, 0 => exact Fin.elim0 (a 0)
  | _ + 1, _ + 1 => exact f.reindex_natural a

/-- The covariant map of augmented symmetric Δ-complexes on all tuples. -/
def branches : Branches.Hom (D.branches s u) (D'.branches s u') where
  app n := componentMap s (f.ordered n)
  naturality := by
    intro m n i x
    obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective (X := (D.ordered u n).pt s) x
    change ZerothHomotopy.mk ((D.orderedMap u i ≫ f.ordered m).an s x) =
      ZerothHomotopy.mk ((f.ordered n ≫ D'.orderedMap u' i).an s x)
    rw [f.ordered_natural]

@[simp] theorem ordered_id (D : ClosedFamily Z ι) (u : Z ⟶ X) (n : ℕ) :
    (id D u).ordered n = 𝟙 _ := by
  cases n with
  | zero => rfl
  | succ n =>
    exact NatTrans.congr_app ((SimplicialObject.cechNerve (C := SFT S)).map_id D.arrow) (op ⦋n⦌)

theorem ordered_comp (n : ℕ) : (g.comp f).ordered n = f.ordered n ≫ g.ordered n := by
  cases n with
  | zero => rfl
  | succ n =>
    exact NatTrans.congr_app
      ((SimplicialObject.cechNerve (C := SFT S)).map_comp f.cover g.cover) (op ⦋n⦌)

@[simp] theorem branches_id (D : ClosedFamily Z ι) (u : Z ⟶ X) :
    (id D u).branches s = Branches.Hom.id (D.branches s u) := by
  apply Branches.Hom.ext
  funext n x
  obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective (X := (D.ordered u n).pt s) x
  change ZerothHomotopy.mk (((id D u).ordered n).an s x) = ZerothHomotopy.mk x
  rw [ordered_id, SFT.id_an]
  rfl

@[simp] theorem branches_comp :
    (g.comp f).branches s = (g.branches s).comp (f.branches s) := by
  apply Branches.Hom.ext
  funext n x
  obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective (X := (D.ordered u n).pt s) x
  change ZerothHomotopy.mk (((g.comp f).ordered n).an s x) =
    ZerothHomotopy.mk ((g.ordered n).an s ((f.ordered n).an s x))
  rw [ordered_comp, SFT.comp_an]
  rfl

open HomologicalComplex

/-- Pullback on the ordinary augmented component cochains. -/
abbrev ordinaryPull := (f.branches s).ordinaryMap

@[reassoc] theorem signedIso_naturality (n : ℕ) :
    homologyMap (dualComplexMap (f.branches s).chainsMap) n ≫ (D.signedIso s u n).hom =
      (D'.signedIso s u' n).hom ≫ homologyMap (f.ordinaryPull s) n := by
  change homologyMap _ n ≫ homologyMap (D.branches s u).dualIso.hom n ≫
    homologyMap (D.branches s u).inclusion n =
      (homologyMap (D'.branches s u').dualIso.hom n ≫ homologyMap (D'.branches s u').inclusion n) ≫
        homologyMap (f.ordinaryPull s) n
  simp only [← homologyMap_comp, ordinaryPull, Branches.Hom.ordinaryMap_dual]

section Distinct

variable [IsLocallyNoetherian S]

/-- On distinct tuples, a refinement can collapse labels. Transport
the chain map through signed coinvariants to handle this case. -/
def strataChains : (D.strata s u).chains ⟶ (D'.strata s u').chains :=
  (D.strataIso s u).hom ≫ (f.branches s).chainsMap ≫ (D'.strataIso s u').inv

@[reassoc] theorem strataChains_include :
    f.strataChains s ≫ (D'.strataIso s u').hom =
      (D.strataIso s u).hom ≫ (f.branches s).chainsMap := by
  rw [strataChains, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

@[simp] theorem strataChains_id (D : ClosedFamily Z ι) (u : Z ⟶ X) :
    (id D u).strataChains s = 𝟙 _ := by
  rw [strataChains, branches_id, Branches.Hom.chainsMap_id, Category.id_comp, Iso.hom_inv_id]

@[simp] theorem strataChains_comp :
    (g.comp f).strataChains s = f.strataChains s ≫ g.strataChains s := by
  simp only [strataChains, branches_comp, Branches.Hom.chainsMap_comp, Category.assoc,
    Iso.inv_hom_id_assoc]

@[reassoc] theorem dual_strataChains :
    dualComplexMap (f.strataChains s) ≫ (dualComplexIso (D.strataIso s u)).inv =
      (dualComplexIso (D'.strataIso s u')).inv ≫ dualComplexMap (f.branches s).chainsMap := by
  change dualComplexMap _ ≫ dualComplexMap (D.strataIso s u).inv =
    dualComplexMap (D'.strataIso s u').inv ≫ dualComplexMap _
  rw [← dualComplexMap_comp, ← dualComplexMap_comp, strataChains, Iso.inv_hom_id_assoc]

end Distinct

end Map

end ClosedFamily

end StackMHS.Boundary
