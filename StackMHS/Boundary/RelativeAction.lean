module

public import StackMHS.Hodge.SimplicialPairDescent
public import StackMHS.Hodge.ActionNatural

/-!
# Relative cohomology of the simplicial nerve of a finite action

For a G-equivariant map of separated finite type schemes the induced
map of action nerves has relative cohomology canonically isomorphic to
the invariant part of relative singular cohomology. The relative group
on the simplicial side is the stable cohomology of the actual cone.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite OAI.NumberTheory.Transcendence
open StackMHS.Betti

namespace StackMHS.OrbitMap

variable {C : Type*} [Category* C] {G : Type} [Group G]
  {A : OrbitMap G C} {F : Cᵒᵖ ⥤ MHSCat.{0}} {V : MHSCat.{0}}
  (e : V ≅ F.obj (op A.total))

/-- Pullback to a model of the total space. -/
def modelPull (A : OrbitMap G C) (F : Cᵒᵖ ⥤ MHSCat.{0})
    (e : V ≅ F.obj (op A.total)) : MHS.Hom (F.obj (op A.base)).str V.str :=
  MHSCat.hom (F.map A.p.op ≫ e.inv)

theorem modelPull_apply (x : F.obj (op A.base)) :
    MHSCat.hom e.hom (modelPull A F e x) = A.restriction F x := by
  change MHSCat.hom ((F.map A.p.op ≫ e.inv) ≫ e.hom) x = _
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]

variable (h : A.Descends F) (ρ : Representation ℚ G V)
    (he : ∀ g x, MHSCat.hom e.hom (ρ g x) = A.action F g (MHSCat.hom e.hom x))

include he in
theorem model_mem (x : V) :
    MHSCat.hom e.hom x ∈ (A.action F).invariants ↔ x ∈ ρ.invariants := by
  constructor
  · intro hx g
    apply ((MHSCat.isIso_iff_bijective e.hom).mp e.isIso_hom).1
    exact (he g x).trans (hx g)
  · intro hx g
    exact (he g x).symm.trans (congrArg (MHSCat.hom e.hom) (hx g))

include h he in
theorem model_range : LinearMap.range (modelPull A F e).toLinearMap = ρ.invariants := by
  ext x
  refine Iff.trans ?_ (model_mem e ρ he x)
  constructor
  · rintro ⟨y, rfl⟩
    rw [modelPull_apply]
    exact A.invariant F y
  · intro hx
    obtain ⟨y, hy⟩ := h.lift _ hx
    refine ⟨y, ?_⟩
    apply ((MHSCat.isIso_iff_bijective e.hom).mp e.isIso_hom).1
    exact (modelPull_apply e y).trans hy

variable (hρ : V.str.IsSub ρ.invariants)

/-- A descent comparison can be evaluated on any equivariant realization
of the total space. -/
def modelIso (h : A.Descends F)
    (he : ∀ g x, MHSCat.hom e.hom (ρ g x) = A.action F g (MHSCat.hom e.hom x)) :
    F.obj (op A.base) ≅ MHSCat.of hρ.sub := by
  let f : F.obj (op A.base) ⟶ MHSCat.of hρ.sub :=
    MHSCat.ofHom ((modelPull A F e).liftSub hρ (model_range e h ρ he).le)
  have hf : IsIso f := by
    apply (MHSCat.isIso_iff_bijective f).mpr
    constructor
    · intro x y heq
      apply h.inj
      rw [← modelPull_apply e x, ← modelPull_apply e y]
      exact congrArg (MHSCat.hom e.hom) (congrArg Subtype.val heq)
    · intro x
      obtain ⟨y, hy⟩ := (model_range e h ρ he).ge x.property
      exact ⟨y, Subtype.ext hy⟩
  exact asIso f

@[reassoc] theorem modelIso_hom :
    (modelIso e ρ hρ h he).hom ≫ MHSCat.ofHom hρ.inclusion ≫ e.hom = F.map A.p.op := by
  apply MHSCat.hom_ext
  apply LinearMap.ext
  intro x
  exact modelPull_apply e x

end StackMHS.OrbitMap

namespace StackMHS.ActionNerve

variable {G K : Type} [Group G] [Finite G] [Field K] (s : K →+* ℂ) (i : ℤ)
    {D X : SchFT K} (b : G →* End D) (a : G →* End X) (u : D ⟶ X)
    (h : ∀ g, (b g).asHom ≫ u = u ≫ (a g).asHom)

/-- The quotient map of simplicial pairs in homogeneous coordinates. -/
def relativeOrbit (h : ∀ g, (b g).asHom ≫ u = u ≫ (a g).asHom) :
    OrbitMap G (SimplicialPair.Pair K) :=
  OrbitMap.arrow (orbit b) (orbit a) (homogeneousOfHom (MonoidHom.id G) u)
    (map b a (MonoidHom.id G) u h)
    (deck_homogeneousOfHom (MonoidHom.id G) u b a h)
    (quotient_map (MonoidHom.id G) u b a h)

theorem relative_descends :
    (relativeOrbit b a u h).Descends (SimplicialPair.cohomology s i) :=
  SimplicialPair.descends s i _ (descends s (i-1) a) (descends s (i-1) b)
    (descends s i a) (descends s i b)

/-- The pair of homogeneous diagrams augments to the original scheme pair. -/
def relativeTotalIso (G : Type) [Group G] [Finite G] (u : D ⟶ X) :
    (relativeFunctor s i).obj (op (Arrow.mk u)) ≅ (SimplicialPair.cohomology s i).obj
      (op (Arrow.mk (homogeneousOfHom (MonoidHom.id G) u))) :=
  SimplicialPair.splitIso s i (Arrow.mk (augmentedMap (MonoidHom.id G) u))
    (extra G D) (extra G X)

/-- The deck action commutes with the augmentation of the pair. -/
def relativeDeck (h : ∀ g, (b g).asHom ≫ u = u ≫ (a g).asHom) (g : G) :
    Arrow.mk (augmentedMap (MonoidHom.id G) u) ⟶
      Arrow.mk (augmentedMap (MonoidHom.id G) u) :=
  Arrow.homMk' (augmentedDeck b g) (augmentedDeck a g)
    (SimplicialObject.Augmented.hom_ext _ _
      (deck_homogeneousOfHom (MonoidHom.id G) u b a h g) (h g))

@[reassoc] theorem relativeTotalIso_equivariant (g : G) :
    (relativeTotalIso s i G u).hom ≫ (SimplicialPair.cohomology s i).map
        ((relativeOrbit b a u h).act g).asHom.op =
      MHSCat.ofHom (relativePull s i u u (a g).asHom (b g).asHom (h g)) ≫
        (relativeTotalIso s i G u).hom :=
  SimplicialPair.splitIso_natural s i (relativeDeck b a u h g)
    (extra G D) (extra G X) (extra G D) (extra G X)

/-- The left action on singular cohomology of the pair uses inverse pullback. -/
def relativeAction (h : ∀ g, (b g).asHom ≫ u = u ≫ (a g).asHom) :
    Representation ℚ G ((relativeFunctor s i).obj (op (Arrow.mk u))) where
  toFun g := (relativePull s i u u (a g⁻¹).asHom (b g⁻¹).asHom (h _)).toLinearMap
  map_one' := by
    have hh : ∀ (v : X ⟶ X) (w : D ⟶ D) (t : w ≫ u = u ≫ v),
        v = 𝟙 X → w = 𝟙 D → relativePull s i u u v w t = MHS.Hom.id _ :=
      fun _ _ _ hv hw => by subst_vars; exact relativePull_id s i u
    rw [hh _ _ _ (by rw [inv_one, map_one]; rfl) (by rw [inv_one, map_one]; rfl)]
    rfl
  map_mul' g k := by
    have hh := relativePull_comp s i u u u (a g⁻¹).asHom (b g⁻¹).asHom (h _)
      (a k⁻¹).asHom (b k⁻¹).asHom (h _)
    have E : ∀ (v : X ⟶ X) (w : D ⟶ D) (t : w ≫ u = u ≫ v),
        v = (a g⁻¹).asHom ≫ (a k⁻¹).asHom → w = (b g⁻¹).asHom ≫ (b k⁻¹).asHom →
        relativePull s i u u v w t =
          (relativePull s i u u (a g⁻¹).asHom (b g⁻¹).asHom (h _)).comp
          (relativePull s i u u (a k⁻¹).asHom (b k⁻¹).asHom (h _)) :=
      fun _ _ _ hv hw => by subst_vars; exact hh.symm
    rw [E _ _ _ (by rw [mul_inv_rev, map_mul]; rfl) (by rw [mul_inv_rev, map_mul]; rfl)]
    rfl

theorem relativeAction_isSub :
    ((relativeFunctor s i).obj (op (Arrow.mk u))).str.IsSub (relativeAction s i b a u h).invariants :=
  (relativeMHS s i u).isSub_invariants (relativeAction s i b a u h)
    (fun g => relativePull s i u u (a g⁻¹).asHom (b g⁻¹).asHom (h _)) (fun _ => rfl)

theorem relative_equivariant (g : G)
    (x : (relativeFunctor s i).obj (op (Arrow.mk u))) :
    MHSCat.hom (relativeTotalIso s i G u).hom (relativeAction s i b a u h g x) =
      (relativeOrbit b a u h).action (SimplicialPair.cohomology s i) g
        (MHSCat.hom (relativeTotalIso s i G u).hom x) :=
  congrArg (fun f => MHSCat.hom f x) (relativeTotalIso_equivariant s i b a u h g⁻¹).symm

/-- Relative cohomology of the normalized action nerve is the invariant
part of the relative singular mixed Hodge structure. -/
def relativeQuotientIso :
    (SimplicialPair.cohomology s i).obj (op (Arrow.mk (map b a (MonoidHom.id G) u h))) ≅
      MHSCat.of (relativeAction_isSub s i b a u h).sub :=
  OrbitMap.modelIso (relativeTotalIso s i G u) (relativeAction s i b a u h)
    (relativeAction_isSub s i b a u h) (relative_descends s i b a u h)
    (relative_equivariant s i b a u h)

@[reassoc] theorem relativeQuotientIso_hom :
    (relativeQuotientIso s i b a u h).hom ≫
      MHSCat.ofHom (relativeAction_isSub s i b a u h).inclusion ≫
      (relativeTotalIso s i G u).hom =
    (SimplicialPair.cohomology s i).map (relativeOrbit b a u h).p.op :=
  OrbitMap.modelIso_hom (relativeTotalIso s i G u) (relative_descends s i b a u h)
    (relativeAction s i b a u h) (relative_equivariant s i b a u h)
    (relativeAction_isSub s i b a u h)

end StackMHS.ActionNerve
