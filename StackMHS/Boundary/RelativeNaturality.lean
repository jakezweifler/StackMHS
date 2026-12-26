module

public import StackMHS.Boundary.RelativeOrbit

/-!
# Naturality of relative finite quotient compact supports

A proper equivariant map need not extend to the given compactifications.
First compare pullback along any extension with invariant proper pullback.
Then use an equivariant refinement of the source to realize the canonical
pullback by an actual map of simplicial pairs.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open OAI.NumberTheory.Transcendence StackMHS.Betti StackMHS.ActionNerve
open scoped StackMHS.Compactification.Extension

namespace StackMHS.ActionNerve

variable {G H : Type} [Group G] [Finite G] [Group H] [Finite H]
    {S : Scheme.{0}} {D E X Y : SFT S} {u : D ⟶ X} {v : E ⟶ Y}
    (φ : G →* H) {f : X ⟶ Y} {k : D ⟶ E} (w : k ≫ v = u ≫ f)

include w in
theorem homogeneous_square :
    homogeneousOfHom φ k ≫ homogeneousOfHom (MonoidHom.id H) v =
      homogeneousOfHom (MonoidHom.id G) u ≫ homogeneousOfHom φ f := by
  ext1 n
  change homogeneousLevel φ k n.unop ≫ homogeneousLevel (MonoidHom.id H) v _ =
    homogeneousLevel (MonoidHom.id G) u n.unop ≫ homogeneousLevel φ f _
  apply Sigma.hom_ext
  intro i
  rw [include_homogeneousLevel_assoc, include_homogeneousLevel_assoc,
    include_homogeneousLevel, include_homogeneousLevel, ← Category.assoc, w, Category.assoc]
  rfl

include w in
theorem augmented_square :
    augmentedMap φ k ≫ augmentedMap (MonoidHom.id H) v =
      augmentedMap (MonoidHom.id G) u ≫ augmentedMap φ f :=
  SimplicialObject.Augmented.hom_ext _ _ (homogeneous_square φ w) w

include w in
theorem map_square {a : G →* End D} {b : G →* End X} {c : H →* End E} {d : H →* End Y}
    (e : ∀ g, (a g).asHom ≫ u = u ≫ (b g).asHom)
    (e' : ∀ h, (c h).asHom ≫ v = v ≫ (d h).asHom)
    (hf : ∀ g, (b g).asHom ≫ f = f ≫ (d (φ g)).asHom)
    (hk : ∀ g, (a g).asHom ≫ k = k ≫ (c (φ g)).asHom) :
    map a c φ k hk ≫ map c d (MonoidHom.id H) v e' =
      map a b (MonoidHom.id G) u e ≫ map b d φ f hf := by
  ext1 n
  change mapLevel φ k n.unop ≫ mapLevel (MonoidHom.id H) v _ =
    mapLevel (MonoidHom.id G) u n.unop ≫ mapLevel φ f _
  apply Sigma.hom_ext
  intro i
  rw [include_mapLevel_assoc, include_mapLevel_assoc, include_mapLevel, include_mapLevel,
    ← Category.assoc, w, Category.assoc]
  rfl

end StackMHS.ActionNerve

namespace StackMHS.Compactification.Action

variable {G H : Type} [Group G] [Finite G] [Group H] [Finite H]
    {K : Type} [Field K] (s : K →+* ℂ) (i : ℤ) {U V : SchFT K}
    {A : Compactification U} {B : Compactification V} {a : G →* End U} {b : H →* End V}
    (r : Action A a) (t : Action B b) (φ : G →* H) {f : U ⟶ V} [IsProper f.hom]
    (l : Extension A B f) (e : ∀ g, (a g).asHom ≫ f = f ≫ (b (φ g)).asHom)

/-- The extension induces a map of normalized action nerve pairs. -/
def nervePairMap (e : ∀ g, (a g).asHom ≫ f = f ≫ (b (φ g)).asHom) :
    r.nervePair ⟶ t.nervePair :=
  Arrow.homMk'
    (ActionNerve.map r.boundary t.boundary φ l.boundaryMap (r.boundaryMap_comm t φ l e))
    (ActionNerve.map r.ambient t.ambient φ l.map (r.ambient_comm t φ l e))
    (map_square φ l.boundary_comm r.boundary_comm t.boundary_comm
      (r.ambient_comm t φ l e) (r.boundaryMap_comm t φ l e))

def totalPairMap : r.supportOrbit.total ⟶ t.supportOrbit.total :=
  Arrow.homMk' (homogeneousOfHom φ l.boundaryMap) (homogeneousOfHom φ l.map)
    (homogeneous_square φ l.boundary_comm)

@[reassoc] theorem supportOrbit_map :
    r.supportOrbit.p ≫ r.nervePairMap t φ l e =
      r.totalPairMap t φ l ≫ t.supportOrbit.p :=
  Arrow.hom_ext _ _
    (quotient_map φ l.boundaryMap r.boundary t.boundary (r.boundaryMap_comm t φ l e))
    (quotient_map φ l.map r.ambient t.ambient (r.ambient_comm t φ l e))

variable [Nonempty (Compactification U)] [Nonempty (Compactification V)]

@[reassoc] theorem totalSupportIso_naturality :
    (t.totalSupportIso s i).hom ≫ (SimplicialPair.cohomology s i).map (r.totalPairMap t φ l).op =
      properPull s i f ≫ (r.totalSupportIso s i).hom := by
  let m := Arrow.homMk' (augmentedMap φ l.boundaryMap) (augmentedMap φ l.map)
    (augmented_square φ l.boundary_comm)
  let p := compactSupportIso s i U A
  let p' := compactSupportIso s i V B
  let q := relativeTotalIso s i G A.inclusion
  let q' := relativeTotalIso s i H B.inclusion
  have h : properPull s i f ≫ p.hom = p'.hom ≫ l.pull s i := properPull_model s i l
  have k : q'.hom ≫ (SimplicialPair.cohomology s i).map (r.totalPairMap t φ l).op =
      l.pull s i ≫ q.hom :=
    SimplicialPair.splitIso_natural s i m (extra G A.boundary) (extra G A.ambient)
      (extra H B.boundary) (extra H B.ambient)
  exact (Category.assoc _ _ _).trans
    ((congrArg (p'.hom ≫ ·) k).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ q.hom) h.symm).trans (Category.assoc _ _ _))))

/-- Under the compact-support isomorphism the simplicial map acts by
the canonical proper pullback on invariants. -/
@[reassoc] theorem nerveSupportIso_naturality :
    (SimplicialPair.cohomology s i).map (r.nervePairMap t φ l e).op ≫
        (r.nerveSupportIso s i).hom =
      (t.nerveSupportIso s i).hom ≫ invariantProperPull s i a b φ f e := by
  have hi : Mono (MHSCat.ofHom (compactAction_isSub s i a).inclusion) :=
    (MHSCat.mono_iff_injective _).mpr (compactAction s i a).invariants.subtype_injective
  apply (cancel_mono (MHSCat.ofHom (compactAction_isSub s i a).inclusion ≫
    (r.totalSupportIso s i).hom)).mp
  rw [Category.assoc, r.nerveSupportIso_hom, Category.assoc,
    invariantProperPull_inclusion_assoc, ← r.totalSupportIso_naturality s i t φ l,
    t.nerveSupportIso_hom_assoc]
  exact FiniteDescent.pull_square (SimplicialPair.cohomology s i) (r.supportOrbit_map t φ l e)

variable {C : Compactification U} (w : Action C a)

/-- A map between compactifications of the same open action realizes the
canonical comparison, even if the map of compactifications is not invertible. -/
theorem compare_hom (m : A ⟶ C) :
    (w.compare s i r).hom = (SimplicialPair.cohomology s i).map
      (r.nervePairMap w (MonoidHom.id G) m.extension (fun _ => by simp)).op := by
  apply (cancel_mono (r.nerveSupportIso s i).hom).mp
  rw [r.nerveSupportIso_naturality, invariantProperPull_id]
  change ((w.nerveSupportIso s i).hom ≫ (r.nerveSupportIso s i).inv) ≫ _ = _
  rw [Category.assoc, Iso.inv_hom_id]


end StackMHS.Compactification.Action

namespace StackMHS.ActionNerve

variable {G H L : Type} [Group G] [Finite G] [Group H] [Finite H] [Group L] [Finite L]
    {K : Type} [Field K] (s : K →+* ℂ) (i : ℤ) {U V W : SchFT K}
    [Nonempty (Compactification U)] [Nonempty (Compactification V)]
    [Nonempty (Compactification W)] (a : G →* End U) (b : H →* End V)
    (φ : G →* H) (f : U ⟶ V) [IsProper f.hom]
    (e : ∀ g, (a g).asHom ≫ f = f ≫ (b (φ g)).asHom)

/-- Pullback on compactly supported cohomology of the finite action nerve. -/
def supportPull (e : ∀ g, (a g).asHom ≫ f = f ≫ (b (φ g)).asHom) :
    compactlySupported s i b ⟶ compactlySupported s i a :=
  (compactlySupportedIso s i b).hom ≫ invariantProperPull s i a b φ f e ≫
    (compactlySupportedIso s i a).inv

@[reassoc] theorem supportPull_invariants :
    supportPull s i a b φ f e ≫ (compactlySupportedIso s i a).hom =
      (compactlySupportedIso s i b).hom ≫ invariantProperPull s i a b φ f e := by
  rw [supportPull, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

@[simp] theorem supportPull_id :
    supportPull s i a a (MonoidHom.id G) (𝟙 U) (fun _ => by simp) = 𝟙 _ := by
  rw [supportPull, invariantProperPull_id, Category.id_comp, Iso.hom_inv_id]

@[reassoc] theorem supportPull_comp (c : L →* End W) (ψ : H →* L) (k : V ⟶ W)
    [IsProper k.hom] (d : ∀ h, (b h).asHom ≫ k = k ≫ (c (ψ h)).asHom) :
    supportPull s i b c ψ k d ≫ supportPull s i a b φ f e =
      supportPull s i a c (ψ.comp φ) (f ≫ k) (equivariant_comp φ f a b c ψ k d e) := by
  apply (cancel_mono (compactlySupportedIso s i a).hom).mp
  rw [Category.assoc, supportPull_invariants, ← Category.assoc, supportPull_invariants,
    supportPull_invariants, Category.assoc, invariantProperPull_comp]

variable {A : Compactification U} {B : Compactification V}

/-- If the proper map extends, pullback is given by that map of simplicial pairs. -/
@[reassoc] theorem supportPull_model (r : A.Action a) (t : B.Action b)
    (l : Compactification.Extension A B f) :
    supportPull s i a b φ f e ≫ (compactificationIso s i a r).hom =
      (compactificationIso s i b t).hom ≫
        (SimplicialPair.cohomology s i).map (r.nervePairMap t φ l e).op := by
  apply (cancel_mono (r.nerveSupportIso s i).hom).mp
  rw [Category.assoc, Category.assoc, r.nerveSupportIso_naturality]
  change supportPull s i a b φ f e ≫
      ((compactlySupportedIso s i a).hom ≫ (r.nerveSupportIso s i).inv) ≫
        (r.nerveSupportIso s i).hom =
    ((compactlySupportedIso s i b).hom ≫ (t.nerveSupportIso s i).inv) ≫
      (t.nerveSupportIso s i).hom ≫ _
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc, Iso.inv_hom_id_assoc,
    supportPull_invariants]

/-- Every equivariant proper map admits this geometric realization after
refining any given compactification of its source. -/
theorem supportPull_realized (A : Compactification U) (t : B.Action b) :
    ∃ (R : Compactification U) (_ : R ⟶ A) (r : R.Action a)
      (l : Compactification.Extension R B f),
      supportPull s i a b φ f e ≫ (compactificationIso s i a r).hom =
        (compactificationIso s i b t).hom ≫
          (SimplicialPair.cohomology s i).map (r.nervePairMap t φ l e).op := by
  obtain ⟨R, ⟨m⟩, ⟨r⟩, ⟨l⟩⟩ := A.exists_equivariant_extension a B f
  exact ⟨R, m, r, l, supportPull_model s i a b φ f e r t l⟩

end StackMHS.ActionNerve
