module

public import StackMHS.Descent.RelativeVertices
public import StackMHS.Descent.CechBaseChange

/-!
# Termwise Čech powers of a simplicial map

If simplices are determined by their images and lifted vertices, then the
same is true for every termwise Čech power over the base. Hence in the
simplicial direction the diagonal and the first projection are homotopy
inverses. No global section of the original map is used here.
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite
open scoped Simplicial

universe v u

namespace StackMHS.Descent.RelativeCech

open CechBaseChange RelativeVertices

variable {C : Type u} [Category.{v} C] {X Y : SimplicialObject C} (f : X ⟶ Y)

/-- The arrows of a simplicial map, organized into a simplicial object. -/
def arrows : SimplicialObject (Arrow C) where
  obj i := Arrow.mk (f.app i)
  map g := Arrow.homMk (X.map g) (Y.map g) (f.naturality g)
  map_id i := by ext <;> simp
  map_comp g h := by ext <;> simp

variable [HasFiniteLimits C]

/-- Take the augmented Čech nerve at each level of the original map. -/
abbrev rows : SimplicialObject (SimplicialObject.Augmented C) :=
  arrows f ⋙ SimplicialObject.augmentedCechNerve

/-- The i-th termwise Čech power of f, in the original simplicial direction. -/
abbrev power (i : SimplexCategoryᵒᵖ) : SimplicialObject C :=
  (rows f ⋙ SimplicialObject.Augmented.drop).flip.obj i

variable (i : SimplexCategoryᵒᵖ)

/-- The common map to the base of all Čech projections. -/
def toBase : power f i ⟶ Y where
  app j := base (f.app j) i
  naturality _ _ _ := WidePullback.lift_base _ _ _ _

/-- The projection to the k-th factor, in each simplicial degree. -/
def projection (k : Fin (i.unop.len + 1)) : power f i ⟶ X where
  app j := proj (f.app j) i k
  naturality _ _ _ := WidePullback.lift_π _ _ _ _ _

@[reassoc]
theorem projection_toBase (k : Fin (i.unop.len + 1)) :
    projection f i k ≫ f = toBase f i := by
  ext j
  exact proj_comp (f.app j) i k

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The map from the constant augmented diagram to the Čech nerve over f. -/
def diagonal : X ⋙ SimplicialObject.Augmented.const ⟶ rows f where
  app j := SimplicialObject.equivalenceLeftToRight _ (Arrow.mk (f.app j))
    (Arrow.homMk (𝟙 _) (f.app j))
  naturality j k g := by
    ext i
    · simp [rows, arrows]
      ext <;> simp
    · simp [rows, arrows]

/-- Diagonal map into one power in the original simplicial direction. -/
def diag : X ⟶ power f i where
  app j := ((diagonal f).app j).left.app i
  naturality _ _ g := congrArg (fun t => t.left.app i) ((diagonal f).naturality g)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem diag_projection (k : Fin (i.unop.len + 1)) : diag f i ≫ projection f i k = 𝟙 X := by
  ext j
  simp [diag, diagonal, projection, proj]

@[reassoc]
theorem diag_toBase : diag f i ≫ toBase f i = f := by
  rw [← projection_toBase f i 0, diag_projection_assoc]

theorem hom_ext (j : SimplexCategoryᵒᵖ) {T : C} {a b : T ⟶ (power f i).obj j}
    (h : a ≫ (toBase f i).app j = b ≫ (toBase f i).app j)
    (h' : ∀ k, a ≫ (projection f i k).app j = b ≫ (projection f i k).app j) : a = b :=
  CechBaseChange.hom_ext (f.app j) i h h'

@[reassoc]
theorem projection_app (j : SimplexCategoryᵒᵖ) (k) :
    (projection f i k).app j ≫ f.app j = (toBase f i).app j :=
  proj_comp (f.app j) i k

/-- Relative zero-coskeletality passes to every Čech power. -/
theorem lifts_toBase (hf : Lifts f) : Lifts (toBase f i) := by
  intro n T y v hv
  have H (k : Fin (i.unop.len + 1)) :=
    hf n T y (fun l => v l ≫ (projection f i k).app _) (fun l => by
      rw [Category.assoc, projection_app, hv])
  choose x hx using fun k => (H k).exists
  let z : T ⟶ (power f i) _⦋n⦌ := lift (f.app (op ⦋n⦌)) i y x (fun k => (hx k).1)
  have zb : z ≫ (toBase f i).app (op ⦋n⦌) = y := lift_base ..
  have zp (k) : z ≫ (projection f i k).app (op ⦋n⦌) = x k := lift_proj ..
  refine ⟨z, ⟨zb, ?_⟩, ?_⟩
  · intro l
    apply hom_ext f i
    · rw [Category.assoc, vertex_naturality, ← Category.assoc, zb, hv]
    · intro k
      rw [Category.assoc, vertex_naturality, ← Category.assoc, zp, (hx k).2]
  · rintro z' ⟨hb, hp⟩
    apply hom_ext f i _ (hb.trans zb.symm)
    intro k
    rw [zp]
    apply (H k).unique _ (hx k)
    refine ⟨?_, ?_⟩
    · rw [Category.assoc, projection_app, hb]
    · intro l
      rw [Category.assoc, ← vertex_naturality, ← Category.assoc, hp]

/-- Every projection is a homotopy inverse to the diagonal. -/
theorem projection_diag_homotopic (hf : Lifts f) (k) :
    Nonempty (SimplicialObject.Homotopy (projection f i k ≫ diag f i) (𝟙 _)) := by
  apply (lifts_toBase f i hf).homotopic
  rw [Category.assoc, diag_toBase, projection_toBase, Category.id_comp]

end StackMHS.Descent.RelativeCech
