module

public import StackMHS.Descent.GroupoidRestriction
public import StackMHS.Descent.GroupoidTwoIso

/-!
# Natural isomorphisms induce simplicial homotopies

The restriction of H along its own source parametrizes arrows of H.
Its second projection is the first one conjugated by the universal
arrow. The unit arrows give a section of both projections. Since the
first projection is fully faithful, this section is a homotopy inverse
on nerves. It follows that the projections are homotopic. Each natural
isomorphism factors through this universal one.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Stacks.Groupoids
open AlgebraicGeometry.GroupoidScheme (Restriction restrict)
open AlgebraicGeometry.GroupoidScheme.Hom (comp id)

namespace StackMHS.Descent.Groupoid

variable {S : Scheme.{0}} {G H : GroupoidScheme S} {f g : GroupoidScheme.Hom G H}
    (X : Restriction H H.source)

/-- The projection of the arrow groupoid to the target, by conjugation. -/
def endpoint : GroupoidScheme.Hom X.groupoid H :=
  conjugate X.hom (eqToHom X.objects_eq) X.mapObjects_eq.symm

/-- The identity of the object scheme of the restriction represents the
universal arrow between its two projections. -/
def pathTwoIso : TwoIso X.hom (endpoint X) :=
  conjugateTwoIso X.hom (eqToHom X.objects_eq) X.mapObjects_eq.symm

/-- Any natural isomorphism factors through the universal arrow. -/
theorem factor_twoIso (α : TwoIso f g) :
    ∃ k : GroupoidScheme.Hom G X.groupoid, comp k X.hom = f ∧ comp k (endpoint X) = g := by
  let v := α.arrow ≫ eqToHom X.objects_eq.symm
  have hv : v ≫ X.hom.mapObjects = f.mapObjects := by
    rw [X.mapObjects_eq, ← Category.assoc, show v ≫ eqToHom X.objects_eq = α.arrow from by
      simp [v], α.source]
  obtain ⟨k, ⟨ho, ha⟩, _⟩ := lift_hom X.hom (restrictionFullyFaithful X) f v hv
  have he : k.mapObjects ≫ X.hom.mapObjects = f.mapObjects := by rw [ho, hv]
  refine ⟨k, CartesianOver.groupoidHom_ext _ _ he ha, (pathTwoIso X).precomp_target k α he ha ?_⟩
  change k.mapObjects ≫ eqToHom X.objects_eq = α.arrow
  simp [ho, v]

variable [IsSFT H.objects.hom] [IsSFT H.arrows.hom]

/-- The two endpoint maps of the arrow groupoid induce homotopic maps of nerves. -/
theorem endpoint_homotopy :
    Nonempty (SimplicialObject.Homotopy (nerveMap X.hom) (nerveMap (endpoint X))) := by
  obtain ⟨k, h, h'⟩ := factor_twoIso X (TwoIso.refl (AlgebraicGeometry.GroupoidScheme.Hom.id H))
  obtain ⟨B⟩ := homotopy_inverse_nerveMap X.hom (restrictionFullyFaithful X) k
    (congrArg (fun b => b.mapObjects) h) (congrArg (fun b => b.mapArrows) h)
  have hh := section_nerveMap (endpoint X) k
    (congrArg (fun b => b.mapObjects) h') (congrArg (fun b => b.mapArrows) h')
  have hp := B.postcomp (nerveMap (endpoint X))
  rw [Category.assoc, hh, Category.comp_id, Category.id_comp] at hp
  exact ⟨hp⟩

variable [IsSFT G.objects.hom] [IsSFT G.arrows.hom]

/-- Internal natural isomorphisms give genuine simplicial homotopies. -/
theorem TwoIso.homotopic (α : TwoIso f g) :
    Nonempty (SimplicialObject.Homotopy (nerveMap f) (nerveMap g)) := by
  let X := restrict H H.source
  obtain ⟨k, h, h'⟩ := factor_twoIso X α
  obtain ⟨B⟩ := endpoint_homotopy X
  rw [← h, ← h', nerveMap_comp k X.hom _ rfl rfl, nerveMap_comp k (endpoint X) _ rfl rfl]
  exact ⟨B.precomp (nerveMap k)⟩

/-- 2-isomorphic morphisms induce the same map on stable cohomology. -/
theorem pullB_eq_of_twoIso (s : S.pt ℂ) (R : Type) [Ring R] (a : ℤ) (α : TwoIso f g) :
    SimplicialBetti.pullB s R a (nerveMap f) = SimplicialBetti.pullB s R a (nerveMap g) :=
  SimplicialBetti.pullS_homotopy (SFT.anFunctor s) R a α.homotopic.some

/-- A fully faithful internal functor with a section on objects induces
an isomorphism, even when the map on objects is not smooth. -/
theorem bijective_nerveMap_of_section (f : GroupoidScheme.Hom G H)
    (s : S.pt ℂ) (R : Type) [Ring R] (a : ℤ) (hf : ∀ T, (f.evaluation T).FullyFaithful)
    (v : H.objects ⟶ G.objects) (hv : v ≫ f.mapObjects = 𝟙 _) :
    Function.Bijective (SimplicialBetti.pullB s R a (nerveMap f)) := by
  obtain ⟨k, ho, ha⟩ := section_hom f hf v hv
  have hv' : k.mapObjects ≫ f.mapObjects = 𝟙 _ := by rw [ho, hv]
  obtain ⟨B⟩ := homotopy_inverse_nerveMap f hf k hv' ha
  have hl := congrArg (SimplicialBetti.pullS (SFT.anFunctor s) R a) (section_nerveMap f k hv' ha)
  have hr := SimplicialBetti.pullS_homotopy (SFT.anFunctor s) R a B
  rw [SimplicialBetti.pullS_comp, SimplicialBetti.pullS_id] at hl hr
  exact Function.bijective_iff_has_inverse.mpr ⟨SimplicialBetti.pullB s R a (nerveMap k),
    fun x => DFunLike.congr_fun hl x, fun x => DFunLike.congr_fun hr x⟩

end StackMHS.Descent.Groupoid
