module

public import StackMHS.Geometry.ActionGroupoid

/-!
# Strings in the action groupoid

The Stacks nerve takes the opposite of the groupoid of points. For
vertices vᵢ x and vⱼ x in positions i ≤ j, the relevant arrow in the
groupoid has label vᵢ vⱼ⁻¹ and starts at vⱼ x.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.Groupoids
open CartesianMonoidalCategory Opposite
open scoped CategoryTheory.MonObj CategoryTheory.MonoidalCategory Simplicial

namespace StackMHS.FiniteAction

open ActionNerve

variable {G : Type} [Group G] {S : Scheme.{0}} {X : SFT S} (a : G →* End X)
    {T : Over S}

local instance constantGrp (G : Type) [Group G] (S : Scheme.{0}) :
    GrpObj (constantGroupSchemeObj G S) := inferInstanceAs (GrpObj (constantGroupScheme G S).X)

theorem leg_one : leg a 1 = (groupoid a).identity := by
  change constantGroupSchemeLeg (base X) (1 : G) =
    ActionGroupoid.identity (constantGroupSchemeObj G S) (base X)
  unfold constantGroupSchemeLeg ActionGroupoid.identity
  exact congrArg (fun f => lift (toUnit (base X) ≫ f) (𝟙 (base X)))
    (constantGroupSchemePoint_one G S).symm

theorem point_mul (S : Scheme.{0}) (g h : G) :
    constantGroupSchemePoint G S g * constantGroupSchemePoint G S h =
      constantGroupSchemePoint G S (g * h) := lift_constantGroupSchemePoint_mul G S g h

theorem comp_leg (x : T ⟶ base X) (g : G) :
    x ≫ leg a g = lift (toUnit T ≫ constantGroupSchemePoint G S g) x := by
  change x ≫ constantGroupSchemeLeg (base X) g = _
  simp [constantGroupSchemeLeg, comp_lift]

theorem compLegs (x y : T ⟶ base X) (g h : G)
    (w : (x ≫ leg a g) ≫ (groupoid a).source = (y ≫ leg a h) ≫ (groupoid a).target) :
    pullback.lift (x ≫ leg a g) (y ≫ leg a h) w ≫ (groupoid a).comp = y ≫ leg a (g * h) := by
  let _ : ModObj (constantGroupSchemeObj G S) (base X) := constantGroupSchemeModObj (base X) (action a)
  refine (ActionGroupoid.composition_eval (constantGroupSchemeObj G S) (base X)
    (x ≫ constantGroupSchemeLeg (base X) g) (y ≫ constantGroupSchemeLeg (base X) h) w).trans ?_
  rw [Category.assoc, Category.assoc, Category.assoc, constantGroupSchemeLeg_snd,
    constantGroupSchemeLeg_fst, constantGroupSchemeLeg_fst, Category.comp_id,
    ← Category.assoc, ← Category.assoc]
  have hx : x ≫ toUnit (base X) = toUnit T := by simp
  have hy : y ≫ toUnit (base X) = toUnit T := by simp
  rw [hx, hy, ← MonObj.comp_mul, point_mul]
  exact (comp_leg a y _).symm

/-- Vertex of the universal homogeneous string. -/
def vertex (g : G) : (groupoid a).Evaluation (base X) := over (a g).asHom

/-- Arrow from the h-vertex to the g-vertex. -/
def edge (g h : G) : vertex a h ⟶ vertex a g where
  arrow := over (a h).asHom ≫ leg a (g * h⁻¹)
  source_eq := by
    exact (Category.assoc _ _ _).trans ((congrArg (over (a h).asHom ≫ ·)
      (leg_source a (g * h⁻¹))).trans (Category.comp_id _))
  target_eq := by
    refine (Category.assoc _ _ _).trans ((congrArg (over (a h).asHom ≫ ·)
      (leg_target a (g * h⁻¹))).trans ?_)
    change over (a h).asHom ≫ over (a (g * h⁻¹)).asHom = over (a g).asHom
    rw [← over_comp, ← End.mul_asHom, ← map_mul, inv_mul_cancel_right]

theorem edge_id (g : G) : edge a g g = 𝟙 _ := by
  apply GroupoidScheme.EvaluationHom.ext
  change over (a g).asHom ≫ leg a (g * g⁻¹) = over (a g).asHom ≫ (groupoid a).identity
  rw [mul_inv_cancel, leg_one]

theorem edge_comp (g h k : G) : edge a h k ≫ edge a g h = edge a g k := by
  apply GroupoidScheme.EvaluationHom.ext
  let w := (edge a g h).source_eq.trans (edge a h k).target_eq.symm
  refine (compLegs a (over (a h).asHom) (over (a k).asHom) (g * h⁻¹) (h * k⁻¹) w).trans ?_
  rw [← mul_assoc, inv_mul_cancel_right]
  rfl

variable {m n : SimplexCategory}

/-- Tuples give strings in the opposite evaluation groupoid. -/
def string (v : Labels G n) : ComposableArrows ((groupoid a).Evaluation (base X))ᵒᵖ n.len where
  obj i := op (vertex a (v i))
  map {i j} _ := (edge a (v i) (v j)).op
  map_id i := congrArg Quiver.Hom.op (edge_id a (v i))
  map_comp {i j k} _ _ := congrArg Quiver.Hom.op (edge_comp a (v i) (v j) (v k)).symm

abbrev diagram := GroupoidScheme.groupoidSimplicialScheme (groupoid a)

def simplex (v : Labels G n) :
    base X ⟶ (diagram a).simplicialScheme.obj (op n) :=
  ((diagram a).pointEquiv n.len (base X)).symm (string a v)

theorem point_simplex (v : Labels G n) :
    (diagram a).pointEquiv n.len (base X) (simplex a v) = string a v :=
  Equiv.apply_symm_apply _ _

theorem simplex_reindex (v : Labels G n) (f : m ⟶ n) :
    simplex a v ≫ (diagram a).simplicialScheme.map f.op = simplex a (reindex f v) := by
  apply ((diagram a).pointEquiv m.len (base X)).injective
  rw [(diagram a).pointEquiv_map, point_simplex, point_simplex]
  rfl

/-- Normalizing a tuple acts on the initial point by the initial label. -/
theorem simplex_normalize (v : Labels G n) :
    over (a (v 0)).asHom ≫ simplex a (normalize v).val = simplex a v := by
  apply ((diagram a).pointEquiv n.len (base X)).injective
  rw [point_simplex]
  apply Descent.Groupoid.string_ext
  · intro i
    rw [(diagram a).pointEquiv_naturality_obj, point_simplex]
    change over (a (v 0)).asHom ≫ over (a (v i * (v 0)⁻¹)).asHom = over (a (v i)).asHom
    rw [← over_comp, ← End.mul_asHom, ← map_mul, inv_mul_cancel_right]
  · intro i j hij
    rw [(diagram a).pointEquiv_naturality_map, point_simplex]
    change over (a (v 0)).asHom ≫ over (a (v j * (v 0)⁻¹)).asHom ≫
      leg a ((v i * (v 0)⁻¹) * (v j * (v 0)⁻¹)⁻¹) =
        over (a (v j)).asHom ≫ leg a (v i * (v j)⁻¹)
    rw [← Category.assoc, ← over_comp, ← End.mul_asHom, ← map_mul, inv_mul_cancel_right]
    simp [mul_assoc]

end StackMHS.FiniteAction
