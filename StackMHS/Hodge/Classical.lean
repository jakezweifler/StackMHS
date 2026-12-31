module

public import StackMHS.Betti.Classical.Sheaf
public import StackMHS.Hodge.Representable

/-!
# Mixed Hodge structures on the classical singular groups of complex points

The underlying vector space uses mathlib's singular simplicial set.
Pullback on this space is induced by the singular cochain functor.
The comparison with the constant sheaf is on the topological complex fiber.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace StackMHS.Betti

section Fiber

variable {S : Scheme.{0}} (s : S.pt ℂ) (n : ℕ) {X Y : SFT S}

scoped instance finiteHsingQ (X : SFT S) :
    FiniteDimensional ℚ (HsingQ (TopCat.of (X.pt s)) n) :=
  (Singular.cohomEquiv (TopCat.of (X.pt s)) n).symm.finiteDimensional

/-- Compare singular cohomology of the fiber with the one-term cell. -/
def classicalCell (X : SFT S) :
    HsingQ (TopCat.of (X.pt s)) n ≃ₗ[ℚ] (Cell.single X).HB s ℚ n :=
  (Singular.cohomEquiv (TopCat.of (X.pt s)) n).trans (Cell.singleB s ℚ n X).symm

theorem classicalCell_natural (f : X ⟶ Y) (x : HsingQ (TopCat.of (Y.pt s)) n) :
    classicalCell s n X (Singular.pull (TopCat.ofHom (f.an s)) n x) =
      Cell.pullB s ℚ n (Cell.singleMap f) (classicalCell s n Y x) := by
  apply (Cell.singleB s ℚ n X).injective
  rw [Cell.singleB_pullB]
  simp only [classicalCell, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  exact Singular.cohomEquiv_natural (TopCat.ofHom (f.an s)) n x

/-- The derived sections of the analytic constant sheaf, in the cell model. -/
def classicalSheaf (X : SFT S) :
    HsingQ (TopCat.of (X.pt s)) n ≃ₗ[ℚ] (Cell.single X).HSh (SFT.anFunctor s) ℚ n :=
  (classicalCell s n X).trans (sheafEquiv _ s ℚ n)

theorem classicalSheaf_natural (f : X ⟶ Y) (x : HsingQ (TopCat.of (Y.pt s)) n) :
    classicalSheaf s n X (Singular.pull (TopCat.ofHom (f.an s)) n x) =
      ((topSites.pre (SFT.anFunctor s)).constants ℚ).hpull (Cell.singleMap f) n
        (classicalSheaf s n Y x) := by
  unfold classicalSheaf
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, classicalCell_natural, sheafEquiv_pullB]

/-- Evaluating the one-term cell gives the direct comparison on the topological site. -/
theorem classicalSheaf_single (X : SFT S) (x : HsingQ (TopCat.of (X.pt s)) n) :
    (Cell.cohSingleIso ((SFT.anFunctor s).op ⋙
      OAI.NumberTheory.Transcendence.Betti.sheafTheory ℚ) X).hom.H n (classicalSheaf s n X x) =
      Singular.fiberSheafEquiv s X n x := by
  have hz := (ZigComparison.zigs (Cell.single X) s ℚ (n : ℤ)).zig_betSh (classicalCell s n X x)
  have hc := (Cell.zig_single_iff X _ _).mp hz
  have h : Cell.singleB s ℚ n X (classicalCell s n X x) =
      Singular.cohomEquiv (TopCat.of (X.pt s)) n x :=
    (Cell.singleB s ℚ n X).apply_symm_apply _
  change OAI.NumberTheory.Transcendence.Betti.ClassZig
    (Cell.singleB s ℚ n X (classicalCell s n X x)) _ at hc
  rw [h] at hc
  exact ((X.bettiRegular s).betSh_eq _ _).mpr hc |>.symm

end Fiber

variable {K : Type} [Field K] (s : K →+* ℂ) (n : ℕ) {X Y : SchFT K}

/-- The geometric mixed Hodge structure on mathlib-based rational cohomology. -/
def classicalMHS (X : SchFT K) : MHS (HsingQ (TopCat.of (X.pt (Sp.pt s))) n) :=
  (schemeMHS s n X).transport (Singular.cohomEquiv (TopCat.of (X.pt (Sp.pt s))) n).symm

/-- The comparison is an isomorphism of mixed Hodge structures. -/
def classicalIso (X : SchFT K) :
    MHSCat.of (classicalMHS s n X) ≅ MHSCat.of (schemeMHS s n X) :=
  (MHS.transportIso (schemeMHS s n X) (Singular.cohomEquiv (TopCat.of (X.pt (Sp.pt s))) n).symm).symm

/-- The usual pullback, with both filtration compatibilities. -/
def classicalPull (f : X ⟶ Y) : MHS.Hom (classicalMHS s n Y) (classicalMHS s n X) :=
  (schemePull s n f).transport
    (Singular.cohomEquiv (TopCat.of (Y.pt (Sp.pt s))) n).symm
    (Singular.cohomEquiv (TopCat.of (X.pt (Sp.pt s))) n).symm
    (Singular.pull (TopCat.ofHom (f.an (Sp.pt s))) n).hom
    (by
      intro x
      apply (Singular.cohomEquiv (TopCat.of (X.pt (Sp.pt s))) n).injective
      rw [LinearEquiv.apply_symm_apply]
      exact ((Singular.cohomEquiv_natural (TopCat.ofHom (f.an (Sp.pt s))) n
        ((Singular.cohomEquiv (TopCat.of (Y.pt (Sp.pt s))) n).symm x)).trans
          (by rw [LinearEquiv.apply_symm_apply]; rfl)).symm)

@[simp] theorem classicalPull_linear (f : X ⟶ Y) :
    (classicalPull s n f).toLinearMap =
      (Singular.pull (TopCat.ofHom (f.an (Sp.pt s))) n).hom := rfl

theorem classical_pure (X : SchFT K) [Smooth X.π] [IsProjective X.π] :
    (classicalMHS s n X).IsPure n :=
  (scheme_pure s n X).transport (Singular.cohomEquiv (TopCat.of (X.pt (Sp.pt s))) n).symm

/-- The Hodge morphism acts by the proved comparison on classes. -/
theorem classicalIso_apply (X : SchFT K) (x : HsingQ (TopCat.of (X.pt (Sp.pt s))) n) :
    MHSCat.hom (classicalIso s n X).hom x =
      Singular.cohomEquiv (TopCat.of (X.pt (Sp.pt s))) n x :=
  (schemeMHS s n X).transportFrom_apply
    (Singular.cohomEquiv (TopCat.of (X.pt (Sp.pt s))) n).symm x

@[simp] theorem classicalPull_id (X : SchFT K) :
    classicalPull s n (𝟙 X) = MHS.Hom.id _ := by
  apply MHS.Hom.ext
  rw [classicalPull_linear, SFT.id_an]
  exact congrArg ModuleCat.Hom.hom
    (Singular.singularCohomologyPullback_id _ (TopCat.of (X.pt (Sp.pt s))) n)

theorem classicalPull_comp {Z : SchFT K} (f : X ⟶ Y) (g : Y ⟶ Z) :
    classicalPull s n (f ≫ g) = (classicalPull s n f).comp (classicalPull s n g) := by
  apply MHS.Hom.ext
  rw [classicalPull_linear, SFT.comp_an]
  exact congrArg ModuleCat.Hom.hom (Singular.singularCohomologyPullback_comp
    (ModuleCat.of ℚ (ULift.{0} ℚ)) (TopCat.ofHom (f.an (Sp.pt s)))
      (TopCat.ofHom (g.an (Sp.pt s))) n)

/-- Rational singular cohomology of complex points, valued in mixed Hodge structures. -/
def classicalCohomology : (SchFT K)ᵒᵖ ⥤ MHSCat.{0} where
  obj A := MHSCat.of (classicalMHS s n A.unop)
  map f := MHSCat.ofHom (classicalPull s n f.unop)
  map_id A := classicalPull_id s n A.unop
  map_comp f g := classicalPull_comp s n g.unop f.unop

theorem classicalIso_natural (f : X ⟶ Y) :
    (classicalCohomology s n).map f.op ≫ (classicalIso s n X).hom =
      (classicalIso s n Y).hom ≫ (schemeCohomology s n).map f.op := by
  apply MHSCat.hom_ext
  apply LinearMap.ext
  intro x
  change HsingQ (TopCat.of (Y.pt (Sp.pt s))) n at x
  change MHSCat.hom (classicalIso s n X).hom (classicalPull s n f x) =
    schemePull s n f (MHSCat.hom (classicalIso s n Y).hom x)
  rw [classicalIso_apply s n X, classicalIso_apply s n Y x]
  exact Singular.cohomEquiv_natural (TopCat.ofHom (f.an (Sp.pt s))) n x

def classicalNatIso : classicalCohomology s n ≅ schemeCohomology s n :=
  NatIso.ofComponents (fun X => classicalIso s n X.unop) (fun f => classicalIso_natural s n f.unop)

/-- Restricting presentation cohomology to schemes recovers the classical functor. -/
def classicalRepresentableIso : Presentation.representable s n ≅ classicalCohomology s n :=
  Presentation.representableIso s n ≪≫ (classicalNatIso s n).symm

end StackMHS.Betti
