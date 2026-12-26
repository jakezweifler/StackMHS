module

public import StackMHS.Descent.Realization
public import StackMHS.Betti.Point.Limits
public import StackMHS.Betti.An.Etale
public import StackMHS.Betti.Lefschetz.TopCart
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.AlgebraicGeometry.PullbackCarrier

/-!
# Čech descent for schemes over a complex point

For separated finite-type schemes over an arbitrary small base S, the
topological fiber functor at a complex point of S preserves finite limits.
A surjective morphism is surjective on these complex points by applying
the closed-point theorem to the scheme-theoretic fibers. In particular,
surjective étale maps have local analytic sections. Čech descent then
follows from the result for maps admitting continuous local sections.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Betti

namespace StackMHS.Descent.SchemeDescent

open SimplicialBetti
variable {S : AlgebraicGeometry.Scheme.{0}} (s : S.pt ℂ)
    {A B D E : SFT S}

/-- A pullback square of SFT schemes gives a pullback of spaces after
passing to the complex fiber at s. -/
theorem an_isPullback {a : D ⟶ A} {b : D ⟶ B} {f : A ⟶ E} {g : B ⟶ E}
    (h : IsPullback a b f g) :
    IsPullback ((SFT.anFunctor s).map a) ((SFT.anFunctor s).map b)
      ((SFT.anFunctor s).map f) ((SFT.anFunctor s).map g) := by
  have hc := SFT.isPullback_hom h
  apply TopCart.isPullback
  refine ⟨?_, ?_, ?_, ((SFT.anFunctor s).map f).hom.continuous,
    ((SFT.anFunctor s).map g).hom.continuous⟩
  · intro x
    exact ConcreteCategory.congr_hom
      (((SFT.anFunctor s).map_comp a f).symm.trans
        ((congrArg (SFT.anFunctor s).map h.w).trans ((SFT.anFunctor s).map_comp b g))) x
  · have he : IsEmbedding (Prod.map (Subtype.val : A.pt s → A.X.pt ℂ)
        (Subtype.val : B.pt s → B.X.pt ℂ)) :=
      IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal
    apply he.of_comp_iff.mp
    exact hc.isEmbedding_pt.comp IsEmbedding.subtypeVal
  · intro x y hxy
    change A.pt s at x
    change B.pt s at y
    have hm : (x.val, y.val) ∈
        Set.range (fun z : D.X.pt ℂ => (a.hom.pt z, b.hom.pt z)) := by
      rw [hc.range_pt]
      exact congrArg Subtype.val hxy
    obtain ⟨z, hz⟩ := hm
    have ha : a.hom.pt z = x.val := congrArg Prod.fst hz
    have hb : b.hom.pt z = y.val := congrArg Prod.snd hz
    have hs : D.π.pt z = s := by rw [← a.pt_over, ha]; exact x.property
    exact ⟨(⟨z, hs⟩ : D.pt s), Subtype.ext ha, Subtype.ext hb⟩

/-- The fiber of the identity scheme morphism over s is a singleton. -/
def an_isTerminal : IsTerminal ((SFT.anFunctor s).obj (SFT.base S)) := by
  let x : (SFT.base S).pt s := ⟨s, Scheme.pt.pt_id _⟩
  refine IsTerminal.ofUniqueHom (fun _ => TopCat.const x) ?_
  intro A f
  apply TopCat.ext
  intro z
  have h := (f z).property
  exact Subtype.ext ((Scheme.pt.pt_id (f z).val).symm.trans h)

/-- Analytification at the fixed base point preserves finite limits,
in particular every finite Čech power. -/
instance anFunctor_preservesFiniteLimits : PreservesFiniteLimits (SFT.anFunctor s) := by
  have : PreservesLimit (Functor.empty.{0} (SFT S)) (SFT.anFunctor s) :=
    preservesLimit_of_preserves_limit_cone (SFT.isTerminal S)
      ((isLimitMapConeEmptyConeEquiv _ _).symm (an_isTerminal s))
  have := preservesLimitsOfShape_pempty_of_preservesTerminal (SFT.anFunctor s)
  have : PreservesLimitsOfShape WalkingCospan (SFT.anFunctor s) :=
    preservesLimitsOfShape_walkingCospan_of_forall_isPullback fun _ _ _ f g _ =>
      have h := IsPullback.of_hasPullback f g
      ⟨_, _, _, h, an_isPullback s h⟩
  exact preservesFiniteLimits_of_preservesTerminal_and_pullbacks _

/-- A quasi-compact, locally finite-type surjection has a lift of each
point valued in an algebraically closed field. Indeed, the nonempty fiber
over the point is quasi-compact and therefore contains a closed point,
which is rational by the algebraically closed field theorem. -/
theorem surjective_pt {K : Type} [Field K] [IsAlgClosed K]
    {U V : AlgebraicGeometry.Scheme.{0}} (f : U ⟶ V)
    [Surjective f] [QuasiCompact f] [LocallyOfFiniteType f] :
    Function.Surjective (f.pt : U.pt K → V.pt K) := by
  intro y
  obtain ⟨z, _⟩ := (pullback.snd f y.hom).surjective (IsLocalRing.closedPoint K)
  obtain ⟨x, _, hx⟩ := (isClosed_univ : IsClosed (Set.univ : Set ↥(pullback f y.hom)))
    |>.exists_closed_singleton ⟨z, Set.mem_univ z⟩
  let u := pointOfClosedPoint (pullback.snd f y.hom) x hx
  refine ⟨⟨u ≫ pullback.fst _ _⟩, Scheme.pt.ext ?_⟩
  change (u ≫ pullback.fst f y.hom) ≫ f = y.hom
  rw [Category.assoc, pullback.condition, ← Category.assoc, pointOfClosedPoint_comp,
    Category.id_comp]

/-- Surjectivity persists on the analytic fiber over a fixed base point. -/
theorem an_surjective (f : A ⟶ B) [Surjective f.hom] :
    Function.Surjective ((SFT.anFunctor s).map f) := by
  intro y
  change B.pt s at y
  obtain ⟨x, hx⟩ := surjective_pt f.hom y.val
  have hs : A.π.pt x = s := by rw [← f.pt_over, hx]; exact y.property
  exact ⟨(⟨x, hs⟩ : A.pt s), Subtype.ext hx⟩

/-- Surjective étale morphisms of schemes give surjective local
homeomorphisms of analytic fibers. -/
theorem an_localSections_etale (f : A ⟶ B) [Surjective f.hom] [Etale f.hom] :
    CechZero.HasLocalSections ((SFT.anFunctor s).map f) :=
  CechZero.hasLocalSections_of_localHomeomorph _ (an_surjective s f)
    (f.hom.isLocalHomeomorph_an (s := s) f.over)

/-- More generally, smooth surjections give local continuous sections
by the local analytic section theorem for smooth morphisms. -/
theorem an_localSections_smooth (f : A ⟶ B) [Surjective f.hom] [Smooth f.hom] :
    CechZero.HasLocalSections ((SFT.anFunctor s).map f) := by
  intro y
  obtain ⟨x, rfl⟩ := an_surjective s f y
  change A.pt s at x
  obtain ⟨g, hg, _, hr⟩ :=
    (f.hom.smoothAt x.val.support).exists_anSection (s := s) (x := x) f.over
  let U : Set (B.pt s) := {z | ContinuousAt g z ∧ f.pt (g z) = z}
  have hU : U ∈ 𝓝 (f.pt x) :=
    (hg.eventually.mono (fun _ hz => hz.continuousAt)).and hr
  exact ⟨U, hU, g, fun _ hz => hz.1.continuousWithinAt, fun _ hz => hz.2⟩

variable (R : Type) [Ring R] (a : ℤ) (X : SimplicialObject.Augmented (SFT S))
    (p : Arrow (SFT S))

/-- An explicit presentation by the finite Čech powers and local sections
on the complex fiber suffice for singular descent. -/
theorem bijective_of_cech (e : X ≅ p.augmentedCechNerve)
    (h : CechZero.HasLocalSections ((SFT.anFunctor s).map p.hom)) :
    Function.Bijective (comparisonS (SFT.anFunctor s) R a X) :=
  Realization.bijective_of_cech (SFT.anFunctor s) R a X p e h

/-- Étale Čech descent with no extra assumptions on the complex point map. -/
theorem bijective_of_etale [Surjective p.hom.hom] [Etale p.hom.hom]
    (e : X ≅ p.augmentedCechNerve) :
    Function.Bijective (comparisonS (SFT.anFunctor s) R a X) :=
  bijective_of_cech s R a X p e (an_localSections_etale s p.hom)

/-- Smooth Čech descent with no extra assumptions on the complex point map. -/
theorem bijective_of_smooth [Surjective p.hom.hom] [Smooth p.hom.hom]
    (e : X ≅ p.augmentedCechNerve) :
    Function.Bijective (comparisonS (SFT.anFunctor s) R a X) :=
  bijective_of_cech s R a X p e (an_localSections_smooth s p.hom)

/-- Comparison in the notation for SFT Betti cohomology. -/
def cechEquiv (h : CechZero.HasLocalSections ((SFT.anFunctor s).map p.hom)) :
    cohom R (p.right.pt s) a ≃ₗ[R] HB s R p.cechNerve a :=
  Realization.cechEquiv (SFT.anFunctor s) R a p h

/-- The pullback is a linear equivalence for every surjective étale map
of SFT schemes. -/
def etaleEquiv [Surjective p.hom.hom] [Etale p.hom.hom] :
    cohom R (p.right.pt s) a ≃ₗ[R] HB s R p.cechNerve a :=
  cechEquiv s R a p (an_localSections_etale s p.hom)

/-- The same linear equivalence holds for smooth surjections. -/
def smoothEquiv [Surjective p.hom.hom] [Smooth p.hom.hom] :
    cohom R (p.right.pt s) a ≃ₗ[R] HB s R p.cechNerve a :=
  cechEquiv s R a p (an_localSections_smooth s p.hom)

theorem cechEquiv_natural {p q : Arrow (SFT S)} (f : p ⟶ q)
    (hp : CechZero.HasLocalSections ((SFT.anFunctor s).map p.hom))
    (hq : CechZero.HasLocalSections ((SFT.anFunctor s).map q.hom))
    (x : cohom R (q.right.pt s) a) :
    pullB s R a (Arrow.mapCechNerve f) (cechEquiv s R a q hq x) =
      cechEquiv s R a p hp (pullH R ((SFT.anFunctor s).map f.right).hom a x) :=
  comparisonS_natural (SFT.anFunctor s) R a (Arrow.mapAugmentedCechNerve f) x

end StackMHS.Descent.SchemeDescent
