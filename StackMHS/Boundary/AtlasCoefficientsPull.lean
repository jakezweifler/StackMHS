module

public import StackMHS.Boundary.AtlasPowers

/-!
# Reindexing the normalization resolution

The Čech nerve of the normalization has all tuple operators, including
permutations. Use the same wide pullbacks as the Čech construction, so
the order-preserving operators agree with the existing simplicial maps.
The degree-zero term of the augmented diagram is the ambient atlas.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open scoped Simplicial

namespace StackMHS

namespace Descent.CechBaseChange

variable {C : Type*} [Category* C] [Limits.HasFiniteLimits C]
    {B D B' D' : C} (p : B ⟶ D) {l m n : ℕ}

/-- Reindex positive Čech powers along an arbitrary function of labels. -/
def reindex (f : Fin (m + 1) → Fin (n + 1)) :
    (nerve p) _⦋n⦌ ⟶ (nerve p) _⦋m⦌ :=
  lift p (op ⦋m⦌) (base p (op ⦋n⦌)) (fun i => proj p (op ⦋n⦌) (f i))
    (fun i => proj_comp p (op ⦋n⦌) (f i))

@[reassoc (attr := simp)] theorem reindex_proj (f : Fin (m + 1) → Fin (n + 1))
    (k : Fin (m + 1)) :
    reindex p f ≫ proj p (op ⦋m⦌) k = proj p (op ⦋n⦌) (f k) :=
  by unfold reindex; exact lift_proj p (op ⦋m⦌) _ _ _ k

@[reassoc (attr := simp)] theorem reindex_base (f : Fin (m + 1) → Fin (n + 1)) :
    reindex p f ≫ base p (op ⦋m⦌) = base p (op ⦋n⦌) :=
  by unfold reindex; exact lift_base p (op ⦋m⦌) _ _ _

theorem reindex_id (n : ℕ) : reindex p (id : Fin (n + 1) → Fin (n + 1)) = 𝟙 _ := by
  apply hom_ext p (op ⦋n⦌)
  · rw [reindex_base, Category.id_comp]
  · intro k
    rw [reindex_proj, Category.id_comp, id_eq]

theorem reindex_comp (f : Fin (l + 1) → Fin (m + 1)) (g : Fin (m + 1) → Fin (n + 1)) :
    reindex p g ≫ reindex p f = reindex p (g ∘ f) := by
  apply hom_ext p (op ⦋l⦌)
  · rw [Category.assoc, reindex_base, reindex_base, reindex_base]
  · intro k
    rw [Category.assoc, reindex_proj, reindex_proj, reindex_proj]
    rfl

variable {p} {p' : B' ⟶ D'} {b : B ⟶ B'} {a : D ⟶ D'}

theorem reindex_changeBase (h : IsPullback p b a p') (f : Fin (m + 1) → Fin (n + 1)) :
    (changeBase h).app (op ⦋n⦌) ≫ reindex p' f =
      reindex p f ≫ (changeBase h).app (op ⦋m⦌) := by
  apply hom_ext p' (op ⦋m⦌)
  · rw [Category.assoc, Category.assoc, reindex_base, changeBase_base, changeBase_base,
      reindex_base_assoc]
  · intro k
    rw [Category.assoc, Category.assoc, reindex_proj, changeBase_proj, changeBase_proj,
      reindex_proj_assoc]

end Descent.CechBaseChange

namespace Boundary.NCAtlas

open Descent.CechBaseChange Ordered

variable {K : Type} [Field K] (A : NCAtlas (Sp K))
    [IsSFT A.groupoid.objects.hom] [IsSFT A.groupoid.arrows.hom] {l m n : ℕ}

/-- The full ordered tuples as a simplicial scheme in the atlas direction. -/
abbrev fullLevel : ℕ → SimplicialObject (SchFT K)
  | 0 => A.ambient
  | n + 1 => A.resolution _⦋n⦌

/-- Reindex the full tuples of branches, retaining the ambient augmentation. -/
def fullPull : {m n : ℕ} → (Fin m → Fin n) → (A.fullLevel n ⟶ A.fullLevel m)
  | 0, 0, _ => 𝟙 _
  | 0, n + 1, _ => A.toAmbient (op ⦋n⦌)
  | _ + 1, 0, f => Fin.elim0 (f 0)
  | _ + 1, _ + 1, f =>
    { app := fun i => reindex (A.normalization.obj i).hom f
      naturality := fun _ _ g => reindex_changeBase (A.cover_cartesian g) f }

theorem fullPull_id (n : ℕ) : A.fullPull (id : Fin n → Fin n) = 𝟙 _ := by
  cases n with
  | zero => rfl
  | succ n =>
    apply NatTrans.ext
    funext i
    exact reindex_id (A.normalization.obj i).hom n

theorem fullPull_comp (f : Fin l → Fin m) (g : Fin m → Fin n) :
    A.fullPull g ≫ A.fullPull f = A.fullPull (g ∘ f) := by
  cases l <;> cases m <;> cases n
  · exact Category.comp_id _
  · exact Category.comp_id _
  · exact Fin.elim0 (g 0)
  · apply NatTrans.ext
    funext i
    exact reindex_base_assoc (A.normalization.obj i).hom g (A.immersion.app i)
  · exact Fin.elim0 (f 0)
  · exact Fin.elim0 (f 0)
  · exact Fin.elim0 (g 0)
  · apply NatTrans.ext
    funext i
    exact reindex_comp (A.normalization.obj i).hom f g

/-- The augmentation face is normalization followed by the closed immersion. -/
theorem fullPull_augmentation (i : Fin 1) :
    A.fullPull i.succAbove = A.toAmbient (op ⦋0⦌) := rfl

/-- All positive cofaces are the original simplicial faces. -/
theorem fullPull_face (i : Fin (n + 2)) : A.fullPull i.succAbove = A.resolution.δ i := rfl

/-- The full diagram extends the Čech simplicial object. -/
theorem fullPull_simplex (f : ⦋m⦌ ⟶ ⦋n⦌) :
    A.fullPull f.toOrderHom = A.resolution.map f.op := rfl

@[reassoc] theorem powerIso_leg (p i : SimplexCategoryᵒᵖ) (k : Fin (p.unop.len + 1)) :
    (A.powerIso p i).hom ≫ fibrePowerLeg (A.branchAt i) (p.unop.len + 1) k =
      (proj (A.normalization.obj i).hom p k).hom :=
  cechPowerIso_leg (A.normalizationAt i).hom (A.ideal i).subschemeι p k

/-- In every atlas degree arbitrary reindexings are the geometric power maps. -/
@[reassoc] theorem powerIso_fullPull (f : Fin (m + 1) → Fin (n + 1)) (i : SimplexCategoryᵒᵖ) :
    ((A.fullPull f).app i).hom ≫ (A.powerIso (op ⦋m⦌) i).hom =
      (A.powerIso (op ⦋n⦌) i).hom ≫ powerMap (A.branchAt i) f := by
  apply powerExtSucc (A.branchAt i)
  intro k
  rw [Category.assoc, Category.assoc, powerMap_leg, powerIso_leg, powerIso_leg]
  exact congrArg SFT.Hom.hom (reindex_proj (A.normalization.obj i).hom f k)

end Boundary.NCAtlas
end StackMHS
