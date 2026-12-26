module

public import StackMHS.Descent.GroupoidLift
public import StacksFrontier.AlgebraicGeometry.Groupoids.Stabilizer.Equivariant.EquivariantScheme

/-!
# Factoring through fully faithful morphisms of groupoid schemes

A lift of the map on objects gives a unique lift of the entire morphism.
In particular, a section on objects extends to a section of groupoid
schemes. We use the identity and composition of Stacks groupoid morphisms
and its description of the evaluation groupoids.
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry Stacks.Groupoids
open Stacks.Groupoids.GroupoidScheme (EvaluationHom)

universe u

namespace StackMHS.Descent.Groupoid

variable {S : Scheme.{u}} {G H K : GroupoidScheme S}

/-- Equality of generalized arrows gives equality after transport of
their endpoints. -/
theorem evalHom_eq {T : Over S} {x y x' y' : G.Evaluation T} (a : x ⟶ y) (b : x' ⟶ y')
    (hx : x = x') (hy : y = y') (h : a.arrow = b.arrow) :
    a = eqToHom hx ≫ b ≫ eqToHom hy.symm := by
  subst x' y'
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact EvaluationHom.ext h

/-- Compose the evaluations using the Stacks composition on morphisms. -/
def compFullyFaithful (g : GroupoidScheme.Hom K G) (f : GroupoidScheme.Hom G H)
    (hg : ∀ T, (g.evaluation T).FullyFaithful)
    (hf : ∀ T, (f.evaluation T).FullyFaithful) (T : Over S) :
    ((AlgebraicGeometry.GroupoidScheme.Hom.comp g f).evaluation T).FullyFaithful := by
  have h : (AlgebraicGeometry.GroupoidScheme.Hom.comp g f).evaluation T =
      g.evaluation T ⋙ f.evaluation T := by
    refine CategoryTheory.Functor.ext (fun x => ?_) ?_
    · exact (Category.assoc _ _ _).symm
    · intro x y p
      refine evalHom_eq _ _ (Category.assoc _ _ _).symm (Category.assoc _ _ _).symm ?_
      exact (Category.assoc p.arrow g.mapArrows f.mapArrows).symm
  rw [h]
  exact (hg T).comp (hf T)

variable (f : GroupoidScheme.Hom G H) (hf : ∀ T, (f.evaluation T).FullyFaithful)

include hf in
theorem arrow_ext {T : Over S} {p q : T ⟶ G.arrows}
    (hs : p ≫ G.source = q ≫ G.source)
    (ht : p ≫ G.target = q ≫ G.target)
    (he : p ≫ f.mapArrows = q ≫ f.mapArrows) : p = q := by
  let x : G.Evaluation T := q ≫ G.source
  let y : G.Evaluation T := q ≫ G.target
  let a : x ⟶ y := ⟨p, hs, ht⟩
  let b : x ⟶ y := ⟨q, rfl, rfl⟩
  have h : a = b := (hf T).map_injective (EvaluationHom.ext he)
  exact congrArg (fun z => z.arrow) h

include hf in
theorem lift_arrow {T : Over S} (x y : T ⟶ G.objects) (k : T ⟶ H.arrows)
    (hs : k ≫ H.source = x ≫ f.mapObjects)
    (ht : k ≫ H.target = y ≫ f.mapObjects) :
    ∃! p : T ⟶ G.arrows, p ≫ G.source = x ∧ p ≫ G.target = y ∧ p ≫ f.mapArrows = k := by
  let e : (f.evaluation T).obj x ⟶ (f.evaluation T).obj y := ⟨k, hs, ht⟩
  let a := (hf T).preimage e
  have he : a.arrow ≫ f.mapArrows = k := congrArg (fun z => z.arrow) ((hf T).map_preimage e)
  refine ⟨a.arrow, ⟨a.source_eq, a.target_eq, he⟩, ?_⟩
  rintro q ⟨hs', ht', he'⟩
  exact arrow_ext f hf (hs'.trans a.source_eq.symm) (ht'.trans a.target_eq.symm)
    (he'.trans he.symm)

include hf in
/-- Lift a groupoid morphism through a fully faithful map, given an
arbitrary compatible map on objects. -/
theorem lift_hom (a : GroupoidScheme.Hom K H) (v : K.objects ⟶ G.objects)
    (hv : v ≫ f.mapObjects = a.mapObjects) :
    ∃! b : GroupoidScheme.Hom K G,
      b.mapObjects = v ∧ b.mapArrows ≫ f.mapArrows = a.mapArrows := by
  obtain ⟨p, ⟨hs, ht, hp⟩, _⟩ := lift_arrow f hf (K.source ≫ v) (K.target ≫ v) a.mapArrows
    (by rw [Category.assoc, hv, a.map_source]) (by rw [Category.assoc, hv, a.map_target])
  let b : GroupoidScheme.Hom K G := {
    mapObjects := v
    mapArrows := p
    map_source := hs
    map_target := ht
    map_identity := by
      apply arrow_ext f hf
      · rw [Category.assoc, G.source_identity, Category.comp_id, Category.assoc,
          hs, ← Category.assoc, K.source_identity, Category.id_comp]
      · rw [Category.assoc, G.target_identity, Category.comp_id, Category.assoc,
          ht, ← Category.assoc, K.target_identity, Category.id_comp]
      · rw [Category.assoc, ← f.map_identity, ← Category.assoc, hv, Category.assoc,
          hp, a.map_identity]
    map_comp := by
      intro T r t w w'
      apply arrow_ext f hf
      · rw [groupoidCompose_source, Category.assoc, hs, ← Category.assoc,
          groupoidCompose_source, Category.assoc, Category.assoc, hs]
      · rw [groupoidCompose_target, Category.assoc, ht, ← Category.assoc,
          groupoidCompose_target, Category.assoc, Category.assoc, ht]
      · have w₀ : (r ≫ a.mapArrows) ≫ H.source = (t ≫ a.mapArrows) ≫ H.target := by
          rw [Category.assoc, a.map_source, ← Category.assoc, w, Category.assoc,
            Category.assoc, a.map_target]
        have w₁ : ((r ≫ p) ≫ f.mapArrows) ≫ H.source = ((t ≫ p) ≫ f.mapArrows) ≫ H.target := by
          simpa only [Category.assoc, hp] using w₀
        rw [Category.assoc, hp, a.map_comp T r t w w₀, f.map_comp _ _ _ w' w₁]
        exact groupoidCompose_arrow_eq _ _ _ _ _ _ (by rw [Category.assoc, hp])
          (by rw [Category.assoc, hp]) }
  refine ⟨b, ⟨rfl, hp⟩, ?_⟩
  rintro b' ⟨hv', hp'⟩
  apply CartesianOver.groupoidHom_ext _ _ hv'
  apply arrow_ext f hf
  · rw [b'.map_source, b.map_source, hv']
  · rw [b'.map_target, b.map_target, hv']
  · exact hp'.trans hp.symm

include hf in
/-- A section on objects extends to a section of the functor. -/
theorem section_hom (v : H.objects ⟶ G.objects) (hv : v ≫ f.mapObjects = 𝟙 _) :
    ∃ b : GroupoidScheme.Hom H G, b.mapObjects = v ∧ b.mapArrows ≫ f.mapArrows = 𝟙 H.arrows :=
  (lift_hom f hf (AlgebraicGeometry.GroupoidScheme.Hom.id H) v hv).exists

variable [IsSFT G.objects.hom] [IsSFT G.arrows.hom]
    [IsSFT H.objects.hom] [IsSFT H.arrows.hom]

/-- A right inverse on objects and arrows is a right inverse on nerves. -/
theorem section_nerveMap (b : GroupoidScheme.Hom H G)
    (ho : b.mapObjects ≫ f.mapObjects = 𝟙 _) (ha : b.mapArrows ≫ f.mapArrows = 𝟙 _) :
    nerveMap b ≫ nerveMap f = 𝟙 (nerve H) := by
  let u := AlgebraicGeometry.GroupoidScheme.Hom.id H
  rw [← nerveMap_comp b f u ho.symm ha.symm, nerveMap_id u rfl rfl]

include hf in
/-- The nerve of a fully faithful functor split on objects is a simplicial
homotopy equivalence. -/
theorem homotopy_inverse_nerveMap (b : GroupoidScheme.Hom H G)
    (ho : b.mapObjects ≫ f.mapObjects = 𝟙 _) (ha : b.mapArrows ≫ f.mapArrows = 𝟙 _) :
    Nonempty (SimplicialObject.Homotopy (nerveMap f ≫ nerveMap b) (𝟙 (nerve G))) := by
  apply (lifts_nerveMap f hf).homotopic
  rw [Category.assoc, section_nerveMap f b ho ha, Category.comp_id, Category.id_comp]

end StackMHS.Descent.Groupoid
