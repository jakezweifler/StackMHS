module

public import StackMHS.Geometry.ActionComparison
public import StackMHS.Geometry.ActionMap

/-!
# Maps of finite action groupoids

An equivariant map with a change of group induces an actual Stacks
groupoid homomorphism. To check compatibility with composition on
arbitrary generalized points, restrict twice to the summands where the
two group labels are constant. This works on disconnected test schemes.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.Groupoids
open CartesianMonoidalCategory Opposite
open scoped CategoryTheory.MonoidalCategory Simplicial

namespace StackMHS.FiniteAction

variable {G H L : Type} [Group G] [Group H] [Group L] {S : Scheme.{0}}
    {X Y Z : SFT S} (a : G →* End X) (b : H →* End Y) (φ : G →* H) (f : X ⟶ Y)
    (e : ∀ g, (a g).asHom ≫ f = f ≫ (b (φ g)).asHom)
    {T P : Over S}

/-- The arrow map on each summand sends (g,x) to (φ(g), f(x)). -/
def mapArrows : (groupoid a).arrows ⟶ (groupoid b).arrows :=
  Cofan.IsColimit.desc (isColimit_constantGroupSchemeTensorCofan (G := G) (base X))
    (fun g => over f ≫ leg b (φ g))

@[reassoc] theorem leg_mapArrows (g : G) :
    leg a g ≫ mapArrows a b φ f = over f ≫ leg b (φ g) :=
  Cofan.IsColimit.fac (isColimit_constantGroupSchemeTensorCofan (G := G) (base X))
    (fun g => over f ≫ leg b (φ g)) g

theorem leg_ext {x y : (groupoid a).arrows ⟶ T}
    (h : ∀ g, leg a g ≫ x = leg a g ≫ y) : x = y :=
  constantGroupSchemeTensor_hom_ext (G := G) (U := base X) h

/-- A generalized point of the arrow scheme is locally labelled by a
single element of the discrete group. -/
theorem arrowPieces (u : T ⟶ (groupoid a).arrows) {x y : T ⟶ P}
    (h : ∀ {Q : Over S} (p : Q ⟶ T) (z : Q ⟶ base X) (g : G),
      p ≫ u = z ≫ leg a g → p ≫ x = p ≫ y) : x = y := by
  let F := fst (constantGroupSchemeObj G S) (base X)
  let m := u ≫ F
  apply hom_ext_of_constantGroupSchemePoint m
  intro g
  let p := pullback.fst m (constantGroupSchemePoint G S g)
  let z : _ ⟶ base X := (p ≫ u) ≫ (groupoid a).source
  apply h p z g
  rw [comp_leg]
  apply CartesianMonoidalCategory.hom_ext
  · rw [lift_fst]
    refine (Category.assoc p u F).trans ?_
    have w : p ≫ m =
        pullback.snd m (constantGroupSchemePoint G S g) ≫ constantGroupSchemePoint G S g :=
      pullback.condition
    exact w.trans (congrArg (· ≫ constantGroupSchemePoint G S g) (Subsingleton.elim _ _))
  · rw [lift_snd]
    rfl

theorem compose_on_pieces (u v : T ⟶ (groupoid a).arrows)
    (w : u ≫ (groupoid a).source = v ≫ (groupoid a).target)
    (p : P ⟶ T) (x y : P ⟶ base X) (g h : G)
    (hu : p ≫ u = x ≫ leg a g) (hv : p ≫ v = y ≫ leg a h) :
    p ≫ (groupoid a).compose u v w = y ≫ leg a (g * h) := by
  have k : (x ≫ leg a g) ≫ (groupoid a).source = (y ≫ leg a h) ≫ (groupoid a).target := by
    rw [← hu, ← hv, Category.assoc, Category.assoc, w]
  have d : p ≫ pullback.lift u v w = pullback.lift (x ≫ leg a g) (y ≫ leg a h) k := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, hu]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, hv]
  unfold GroupoidScheme.compose
  rw [← Category.assoc, d, compLegs]

theorem mapArrows_comp (u v : T ⟶ (groupoid a).arrows)
    (w : u ≫ (groupoid a).source = v ≫ (groupoid a).target)
    (w' : (u ≫ mapArrows a b φ f) ≫ (groupoid b).source =
      (v ≫ mapArrows a b φ f) ≫ (groupoid b).target) :
    (groupoid a).compose u v w ≫ mapArrows a b φ f =
      (groupoid b).compose (u ≫ mapArrows a b φ f) (v ≫ mapArrows a b φ f) w' := by
  apply arrowPieces a u
  intro P p x g hu
  apply arrowPieces a (p ≫ v)
  intro Q q y h hv
  have hu' : (q ≫ p) ≫ u = (q ≫ x) ≫ leg a g := by rw [Category.assoc, hu, Category.assoc]
  have hv' : (q ≫ p) ≫ v = y ≫ leg a h := (Category.assoc _ _ _).trans hv
  have eu : (q ≫ p) ≫ u ≫ mapArrows a b φ f = ((q ≫ x) ≫ over f) ≫ leg b (φ g) := by
    rw [← Category.assoc, hu', Category.assoc, leg_mapArrows]
    simp only [Category.assoc]
  have ev : (q ≫ p) ≫ v ≫ mapArrows a b φ f = (y ≫ over f) ≫ leg b (φ h) := by
    rw [← Category.assoc, hv', Category.assoc, leg_mapArrows, Category.assoc]
  rw [← Category.assoc, ← Category.assoc, compose_on_pieces a u v w _ _ _ _ _ hu' hv',
    ← Category.assoc q p, compose_on_pieces b _ _ w' _ _ _ _ _ eu ev, Category.assoc,
    leg_mapArrows, map_mul, Category.assoc]

theorem mapArrows_source :
    mapArrows a b φ f ≫ (groupoid b).source = (groupoid a).source ≫ over f := by
  apply leg_ext
  intro g
  refine (leg_mapArrows_assoc a b φ f g (groupoid b).source).trans ?_
  refine (congrArg (over f ≫ ·) (leg_source b (φ g))).trans ?_
  exact (Category.comp_id _).trans (leg_source_assoc a g (over f)).symm

include e in
theorem mapArrows_target :
    mapArrows a b φ f ≫ (groupoid b).target = (groupoid a).target ≫ over f := by
  apply leg_ext
  intro g
  refine (leg_mapArrows_assoc a b φ f g (groupoid b).target).trans ?_
  refine (congrArg (over f ≫ ·) (leg_target b (φ g))).trans ?_
  exact (congrArg over (e g).symm).trans (leg_target_assoc a g (over f)).symm

theorem mapArrows_identity :
    over f ≫ (groupoid b).identity = (groupoid a).identity ≫ mapArrows a b φ f := by
  have h := leg_mapArrows a b φ f 1
  rw [map_one] at h
  exact (congrArg (over f ≫ ·) (leg_one b).symm).trans
    (h.symm.trans (congrArg (· ≫ mapArrows a b φ f) (leg_one a)))

/-- The homomorphism to the action groupoid on Y. -/
def hom (e : ∀ g, (a g).asHom ≫ f = f ≫ (b (φ g)).asHom) :
    GroupoidScheme.Hom (groupoid a) (groupoid b) where
  mapObjects := over f
  mapArrows := mapArrows a b φ f
  map_source := mapArrows_source a b φ f
  map_target := mapArrows_target a b φ f e
  map_identity := mapArrows_identity a b φ f
  map_comp _ := mapArrows_comp a b φ f

@[simp] theorem hom_id :
    hom a a (MonoidHom.id G) (𝟙 X) (fun _ => by simp) =
      GroupoidScheme.Hom.id (groupoid a) := by
  apply CartesianOver.groupoidHom_ext
  · rfl
  change mapArrows a a (MonoidHom.id G) (𝟙 X) = 𝟙 _
  apply leg_ext
  intro g
  rw [leg_mapArrows, over_id, Category.id_comp, Category.comp_id]
  rfl

theorem hom_comp (c : L →* End Z) (ψ : H →* L) (k : Y ⟶ Z)
    (d : ∀ h, (b h).asHom ≫ k = k ≫ (c (ψ h)).asHom) :
    GroupoidScheme.Hom.comp (hom a b φ f e) (hom b c ψ k d) =
      hom a c (ψ.comp φ) (f ≫ k) (ActionNerve.equivariant_comp φ f a b c ψ k d e) := by
  apply CartesianOver.groupoidHom_ext
  · rfl
  change mapArrows a b φ f ≫ mapArrows b c ψ k = mapArrows a c (ψ.comp φ) (f ≫ k)
  apply leg_ext
  intro g
  rw [leg_mapArrows_assoc, leg_mapArrows, leg_mapArrows, over_comp, Category.assoc]
  rfl

open ActionNerve

/-- The map sends each homogeneous string to the string on f(x) with
the labels transported by φ. -/
@[reassoc] theorem simplex_map {n : SimplexCategory} (v : Labels G n) :
    simplex a v ≫ (Descent.Groupoid.mapDiagram (hom a b φ f e)
      (diagram a) (diagram b)).app (op n) = over f ≫ simplex b (mapLabels φ v) := by
  apply ((diagram b).pointEquiv n.len (base X)).injective
  rw [Descent.Groupoid.mapDiagram_point, point_simplex]
  apply Descent.Groupoid.string_ext
  · intro i
    rw [(diagram b).pointEquiv_naturality_obj, point_simplex]
    exact congrArg over (e (v i))
  · intro i j hij
    rw [(diagram b).pointEquiv_naturality_map, point_simplex]
    change (over (a (v j)).asHom ≫ leg a (v i * (v j)⁻¹)) ≫ mapArrows a b φ f =
      over f ≫ over (b (φ (v j))).asHom ≫ leg b (φ (v i) * (φ (v j))⁻¹)
    rw [Category.assoc, leg_mapArrows, ← Category.assoc, ← over_comp, e, over_comp,
      Category.assoc, map_mul, map_inv]

variable [Finite G] [Finite H] [Finite L]

/-- The corresponding morphism of SFT presentations. -/
def presentationMap (e : ∀ g, (a g).asHom ≫ f = f ≫ (b (φ g)).asHom) :
    presentation a ⟶ presentation b :=
  hom a b φ f e

@[simp] theorem presentationMap_id :
    presentationMap a a (MonoidHom.id G) (𝟙 X) (fun _ => by simp) = 𝟙 _ := hom_id a

@[reassoc] theorem presentationMap_comp (c : L →* End Z) (ψ : H →* L) (k : Y ⟶ Z)
    (d : ∀ h, (b h).asHom ≫ k = k ≫ (c (ψ h)).asHom) :
    presentationMap a b φ f e ≫ presentationMap b c ψ k d =
      presentationMap a c (ψ.comp φ) (f ≫ k)
        (ActionNerve.equivariant_comp φ f a b c ψ k d e) :=
  hom_comp a b φ f e c ψ k d

theorem levelIso_natural (n : SimplexCategory) :
    over (mapLevel φ f n) ≫ (levelIso b n.len).hom =
      (levelIso a n.len).hom ≫
        (Descent.Groupoid.mapDiagram (hom a b φ f e) (diagram a) (diagram b)).app (op n) := by
  apply over_ext
  intro v
  have h := congrArg over (include_mapLevel φ f v)
  rw [over_comp, over_comp] at h
  rw [← Category.assoc, h, Category.assoc, incl_levelIso, incl_levelIso_assoc, simplex_map]
  rfl

/-- The isomorphism with the Stacks groupoid nerve is natural for all
equivariant maps, including group change. -/
@[reassoc] theorem nerveIso_natural :
    ActionNerve.map a b φ f e ≫ (nerveIso b).hom =
      (nerveIso a).hom ≫ Descent.Groupoid.nerveMap (hom a b φ f e) := by
  ext1 n
  apply SFT.Hom.ext
  exact congrArg Over.Hom.left (levelIso_natural a b φ f e n.unop)

omit [Finite G] [Finite H] in
/-- Commutative squares of equivariant maps give strictly commutative
squares of Stacks homomorphisms. -/
theorem hom_square {D E : SFT S} (u : D ⟶ X) (v : E ⟶ Y) (k : D ⟶ E)
    (w : k ≫ v = u ≫ f) (x : G →* End D) (y : H →* End E)
    (hu : ∀ g, (x g).asHom ≫ u = u ≫ (a g).asHom)
    (hv : ∀ h, (y h).asHom ≫ v = v ≫ (b h).asHom)
    (hk : ∀ g, (x g).asHom ≫ k = k ≫ (y (φ g)).asHom) :
    GroupoidScheme.Hom.comp (hom x y φ k hk) (hom y b (MonoidHom.id H) v hv) =
      GroupoidScheme.Hom.comp (hom x a (MonoidHom.id G) u hu) (hom a b φ f e) := by
  rw [hom_comp, hom_comp]
  apply CartesianOver.groupoidHom_ext
  · exact congrArg over w
  · exact congrArg (mapArrows x b φ) w

end StackMHS.FiniteAction
