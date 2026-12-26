module

public import StackMHS.Descent.GroupoidNerve
public import StacksFrontier.AlgebraicGeometry.Groupoids.Stabilizer.Evaluation

/-!
# Morphisms of the pinned Stacks groupoid nerves

A morphism of groupoid schemes in Stacks induces a functor on generalized
points and hence a map of their composable strings. The public point
equivalences of Tag 07TN are natural in both the test scheme and the
simplex, so the induced maps are represented by morphisms of simplicial
schemes. No arbitrary choices of inverse images of individual points enter.
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
open Stacks.Groupoids Stacks.Groupoids.GroupoidScheme
open scoped Simplicial

universe u
namespace StackMHS.Descent.Groupoid

variable {S : Scheme.{u}} {G H K : GroupoidScheme S} {T : Over S}

/-- Extensionality for an arrow in the opposite groupoid of generalized points. -/
theorem hom_eq {x y x' y' : (G.Evaluation T)ᵒᵖ}
    (f : x ⟶ y) (g : x' ⟶ y') (hx : x = x') (hy : y = y')
    (h : f.unop.arrow = g.unop.arrow) :
    f = eqToHom hx ≫ g ≫ eqToHom hy.symm := by
  subst x' y'
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
  exact Quiver.Hom.unop_inj (EvaluationHom.ext h)

/-- A string is determined by its object and arrow coordinates. -/
theorem string_ext {n : ℕ} {a b : ComposableArrows (G.Evaluation T)ᵒᵖ n}
    (h : ∀ i, (a.obj i).unop = (b.obj i).unop)
    (e : ∀ i j (hij : i ≤ j), (a.map (homOfLE hij)).unop.arrow =
      (b.map (homOfLE hij)).unop.arrow) : a = b := by
  refine ComposableArrows.ext (fun i => congrArg op (h i)) ?_
  intro i hi
  exact hom_eq _ _ (congrArg op (h ⟨i,by omega⟩)) (congrArg op (h ⟨i+1,by omega⟩))
    (e ⟨i,by omega⟩ ⟨i+1,by omega⟩ (by simp [Fin.le_def]))
variable (f : GroupoidScheme.Hom G H)

/-- The Stacks evaluation functor on groupoids of generalized points, Tag 0231. -/
abbrev evaluation (T : Over S) : G.Evaluation T ⥤ H.Evaluation T := f.evaluation T


variable (X : G.GroupoidSimplicialScheme) (Y : H.GroupoidSimplicialScheme) (n : ℕ)

/-- The map on generalized n-simplices sends a string to its image. -/
def mapPoint (x : T ⟶ X.simplicialScheme _⦋n⦌) : T ⟶ Y.simplicialScheme _⦋n⦌ :=
  (Y.pointEquiv n T).symm (X.pointEquiv n T x ⋙ (evaluation f T).op)

theorem mapPoint_spec (x : T ⟶ X.simplicialScheme _⦋n⦌) :
    Y.pointEquiv n T (mapPoint f X Y n x) = X.pointEquiv n T x ⋙ (evaluation f T).op :=
  (Y.pointEquiv n T).apply_symm_apply _

theorem mapPoint_natural {T' : Over S} (g : T' ⟶ T) (x : T ⟶ X.simplicialScheme _⦋n⦌) :
    mapPoint f X Y n (g ≫ x) = g ≫ mapPoint f X Y n x := by
  apply (Y.pointEquiv n T').injective
  rw [mapPoint_spec]
  apply string_ext
  · intro i
    rw [Y.pointEquiv_naturality_obj, mapPoint_spec]
    change ((X.pointEquiv n T' (g ≫ x)).obj i).unop ≫ f.mapObjects =
      g ≫ ((X.pointEquiv n T x).obj i).unop ≫ f.mapObjects
    rw [X.pointEquiv_naturality_obj, Category.assoc]
  · intro i j hij
    rw [Y.pointEquiv_naturality_map, mapPoint_spec]
    change ((X.pointEquiv n T' (g ≫ x)).map (homOfLE hij)).unop.arrow ≫ f.mapArrows =
      g ≫ ((X.pointEquiv n T x).map (homOfLE hij)).unop.arrow ≫ f.mapArrows
    rw [X.pointEquiv_naturality_map, Category.assoc]

theorem mapPoint_operator {m n : ℕ} (g : ⦋m⦌ ⟶ ⦋n⦌)
    (x : T ⟶ X.simplicialScheme _⦋n⦌) :
    mapPoint f X Y m (x ≫ X.simplicialScheme.map g.op) =
      mapPoint f X Y n x ≫ Y.simplicialScheme.map g.op := by
  apply (Y.pointEquiv m T).injective
  rw [mapPoint_spec, X.pointEquiv_map, Y.pointEquiv_map, mapPoint_spec]
  rfl

/-- The map on simplicial schemes over S, for any choice of nerve with
the prescribed point equivalences. -/
def mapDiagram : X.simplicialScheme ⟶ Y.simplicialScheme where
  app i := mapPoint f X Y i.unop.len (𝟙 _)
  naturality i j g := by
    have a := mapPoint_natural f X Y j.unop.len (X.simplicialScheme.map g) (𝟙 _)
    have b := mapPoint_operator f X Y g.unop (𝟙 _)
    rw [Category.comp_id] at a
    rw [Category.id_comp] at b
    exact a.symm.trans b

theorem mapDiagram_point (x : T ⟶ X.simplicialScheme _⦋n⦌) :
    Y.pointEquiv n T (x ≫ (mapDiagram f X Y).app (op ⦋n⦌)) =
      X.pointEquiv n T x ⋙ (evaluation f T).op := by
  change Y.pointEquiv n T (x ≫ mapPoint f X Y n (𝟙 _)) = _
  rw [← mapPoint_natural, Category.comp_id, mapPoint_spec]

theorem mapDiagram_objects :
    (mapDiagram f X Y).app (op ⦋0⦌) ≫ Y.objectsIso.hom = X.objectsIso.hom ≫ f.mapObjects := by
  have h := mapDiagram_point f X Y 0 (𝟙 _)
  rw [Category.id_comp] at h
  rw [← Y.pointEquiv_zero, h]
  change ((X.pointEquiv 0 _ (𝟙 _)).obj 0).unop ≫ f.mapObjects = _
  rw [X.pointEquiv_zero, Category.id_comp]

theorem mapDiagram_arrows :
    (mapDiagram f X Y).app (op ⦋1⦌) ≫ Y.arrowsIso.hom = X.arrowsIso.hom ≫ f.mapArrows := by
  have h := mapDiagram_point f X Y 1 (𝟙 _)
  rw [Category.id_comp] at h
  rw [← Y.pointEquiv_one, h]
  change ((X.pointEquiv 1 _ (𝟙 _)).map
    (homOfLE (show (0 : Fin 2) ≤ 1 by decide))).unop.arrow ≫ f.mapArrows = _
  rw [X.pointEquiv_one, Category.id_comp]

section SFT

variable [IsSFT G.objects.hom] [IsSFT G.arrows.hom]
    [IsSFT H.objects.hom] [IsSFT H.arrows.hom]

/-- The simplicial map over S in the category of separated finite-type schemes. -/
def nerveMap : nerve G ⟶ nerve H :=
  diagramMap _ _ _ _ (mapDiagram f (groupoidSimplicialScheme G) (groupoidSimplicialScheme H))

@[reassoc] theorem nerveMap_objects :
    (nerveMap f).app (op ⦋0⦌) ≫ (objectsIso H).hom =
      (objectsIso G).hom ≫ mapOver f.mapObjects :=
  SFT.Hom.ext (congrArg (fun g => g.left) (mapDiagram_objects f
    (groupoidSimplicialScheme G) (groupoidSimplicialScheme H)))

@[reassoc] theorem nerveMap_arrows :
    (nerveMap f).app (op ⦋1⦌) ≫ (arrowsIso H).hom =
      (arrowsIso G).hom ≫ mapOver f.mapArrows :=
  SFT.Hom.ext (congrArg (fun g => g.left) (mapDiagram_arrows f
    (groupoidSimplicialScheme G) (groupoidSimplicialScheme H)))

end SFT

section Functoriality

variable [IsSFT G.objects.hom] [IsSFT G.arrows.hom]
    [IsSFT H.objects.hom] [IsSFT H.arrows.hom]
    [IsSFT K.objects.hom] [IsSFT K.arrows.hom]

/-- A map into a groupoid nerve is determined by its objects and arrows. -/
theorem map_ext {A : SimplicialObject (SFT S)} {u v : A ⟶ nerve G}
    (h₀ : u.app (op ⦋0⦌) = v.app (op ⦋0⦌)) (h₁ : u.app (op ⦋1⦌) = v.app (op ⦋1⦌)) :
    u = v := by
  have h (n : ℕ) : u.app (op ⦋n⦌) = v.app (op ⦋n⦌) := by
    induction n with
    | zero => exact h₀
    | succ n ih =>
      apply (segal G n).hom_ext
      · rw [← u.naturality, ← v.naturality, h₁]
      · rw [← u.naturality, ← v.naturality, ih]
  exact NatTrans.ext (funext fun i => h i.unop.len)

/-- A morphism which is the identity on objects and arrows induces the identity. -/
theorem nerveMap_id (u : GroupoidScheme.Hom G G) (ho : u.mapObjects = 𝟙 G.objects)
    (ha : u.mapArrows = 𝟙 G.arrows) : nerveMap u = 𝟙 (nerve G) := by
  apply map_ext
  · rw [← cancel_mono (objectsIso G).hom, nerveMap_objects, ho, mapOver_id, Category.comp_id,
      NatTrans.id_app, Category.id_comp]
  · rw [← cancel_mono (arrowsIso G).hom, nerveMap_arrows, ha, mapOver_id, Category.comp_id,
      NatTrans.id_app, Category.id_comp]

/-- Compatibility with composition, independent of how composition
of groupoid homomorphisms was constructed. -/
theorem nerveMap_comp (g : GroupoidScheme.Hom H K) (u : GroupoidScheme.Hom G K)
    (ho : u.mapObjects = f.mapObjects ≫ g.mapObjects)
    (ha : u.mapArrows = f.mapArrows ≫ g.mapArrows) :
    nerveMap u = nerveMap f ≫ nerveMap g := by
  apply map_ext
  · rw [← cancel_mono (objectsIso K).hom, nerveMap_objects, ho, mapOver_comp,
      NatTrans.comp_app, Category.assoc, nerveMap_objects, nerveMap_objects_assoc]
  · rw [← cancel_mono (arrowsIso K).hom, nerveMap_arrows, ha, mapOver_comp,
      NatTrans.comp_app, Category.assoc, nerveMap_arrows, nerveMap_arrows_assoc]

end Functoriality

end StackMHS.Descent.Groupoid
