module

public import StackMHS.Boundary.Ordered
public import StacksFrontier.AlgebraicGeometry.Morphisms.EtaleBasics.NormalCrossings.EtaleNormalization
public import StacksFrontier.AlgebraicGeometry.Morphisms.EtaleBasics.NormalCrossings.FibrePowerBaseChange

/-!
# Cartesian maps of ordered branch schemes

Both the zeroth and first powers are included. The comparison morphisms
are maps of schemes, so the construction can be used with either algebraic
connected components or mixed Hodge structures on Betti cohomology.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Limits Stacks.Divisors

universe u

namespace StackMHS.Boundary.Ordered

variable {B X B' X' : Scheme.{u}} {ν : B ⟶ X} {μ : B' ⟶ X'}
    {b : B ⟶ B'} {a : X ⟶ X'} (h : IsPullback ν b a μ) {m n : ℕ}

theorem powerMap_baseChange (f : Fin m → Fin n) :
    powerMap ν f ≫ fibrePowerBaseChangeMap h m =
      fibrePowerBaseChangeMap h n ≫ powerMap μ f := by
  apply powerExt μ
  · rw [Category.assoc, Category.assoc, powerMap_proj,
      ← (isPullback_fibrePowerBaseChangeMap h m).w, powerMap_proj_assoc,
      (isPullback_fibrePowerBaseChangeMap h n).w]
  · intro i
    rw [Category.assoc, Category.assoc, powerMap_leg, fibrePowerBaseChangeMap_comp_leg,
      powerMap_leg_assoc, fibrePowerBaseChangeMap_comp_leg]

variable [IsSeparated ν] [IsSeparated μ]

/-- The common point of a tuple of distinct branches. -/
abbrev point (ν : B ⟶ X) [IsSeparated ν] (n : ℕ) :
    (distinctOpen ν n).toScheme ⟶ X := (distinctOpen ν n).ι ≫ fibrePowerProj ν n

@[reassoc (attr := simp)] theorem select_point (ν : B ⟶ X) [IsSeparated ν]
    (ι : Fin m ↪ Fin n) : select ν ι ≫ point ν m = point ν n := by
  rw [point, point, select_ι_assoc, powerMap_proj]

theorem distinct_baseChange (n : ℕ) :
    distinctOpen ν n = fibrePowerBaseChangeMap h n ⁻¹ᵁ distinctOpen μ n :=
  TopologicalSpace.Opens.ext (fibrePowerDistinctLocus_eq_preimage h n)

/-- Base change of ordered branches along a Cartesian change of charts. -/
def transport (n : ℕ) : (distinctOpen ν n).toScheme ⟶ (distinctOpen μ n).toScheme :=
  (fibrePowerBaseChangeMap h n).resLE _ _ (distinct_baseChange h n).le

@[reassoc (attr := simp)] theorem transport_ι (n : ℕ) :
    transport h n ≫ (distinctOpen μ n).ι =
      (distinctOpen ν n).ι ≫ fibrePowerBaseChangeMap h n :=
  Scheme.Hom.resLE_comp_ι ..

private theorem restrict_square {T U Y Z : Scheme.{u}} {p : T ⟶ U} {q : T ⟶ Y}
    {f : U ⟶ Z} {r : Y ⟶ Z} (sq : IsPullback p q f r) (V : Y.Opens) (W : T.Opens)
    (e : W = q ⁻¹ᵁ V) :
    IsPullback (W.ι ≫ p) (q.resLE V W e.le) f (V.ι ≫ r) := by
  subst W
  exact isPullback_resLE_preimage sq V

theorem isPullback_transport (n : ℕ) :
    IsPullback (point ν n) (transport h n) a (point μ n) :=
  restrict_square (isPullback_fibrePowerBaseChangeMap h n) _ _ (distinct_baseChange h n)

@[reassoc] theorem select_transport (ι : Fin m ↪ Fin n) :
    select ν ι ≫ transport h m = transport h n ≫ select μ ι := by
  rw [← cancel_mono (distinctOpen μ m).ι, Category.assoc, Category.assoc,
    transport_ι, select_ι_assoc, select_ι, transport_ι_assoc, powerMap_baseChange]

theorem distinct_low (ν : B ⟶ X) [IsSeparated ν] (n : ℕ) [Subsingleton (Fin n)] :
    distinctOpen ν n = ⊤ := by
  exact top_unique fun _ _ i j h => (h (Subsingleton.elim i j)).elim

/-- At most one branch imposes no distinctness condition. -/
def lowIso (ν : B ⟶ X) [IsSeparated ν] (n : ℕ) [Subsingleton (Fin n)] :
    (distinctOpen ν n).toScheme ≅ fibrePower ν n :=
  have : IsIso (distinctOpen ν n).ι := isIso_of_isOpenImmersion_of_opensRange_eq_top _
    ((Scheme.Opens.opensRange_ι _).trans (distinct_low ν n))
  asIso (distinctOpen ν n).ι

/-- Degree zero is the ambient scheme. -/
def augmentationIso (ν : B ⟶ X) [IsSeparated ν] : (distinctOpen ν 0).toScheme ≅ X :=
  lowIso ν 0

theorem augmentationIso_hom (ν : B ⟶ X) [IsSeparated ν] :
    (augmentationIso ν).hom = point ν 0 := (Category.comp_id _).symm

/-- Degree one is the scheme of branches. -/
def vertexIso (ν : B ⟶ X) [IsSeparated ν] : (distinctOpen ν 1).toScheme ≅ B :=
  lowIso ν 1 ≪≫ fibrePowerOneIso ν

@[reassoc] theorem vertexIso_hom (ν : B ⟶ X) [IsSeparated ν] :
    (vertexIso ν).hom ≫ ν = point ν 1 := by
  rw [vertexIso, Iso.trans_hom, Category.assoc, fibrePowerOneIso_hom, fibrePowerLeg_comp]
  rfl

/-- The augmentation face is the branch morphism itself. -/
theorem select_zero (ν : B ⟶ X) [IsSeparated ν] (ι : Fin 0 ↪ Fin 1) :
    select ν ι ≫ (augmentationIso ν).hom = (vertexIso ν).hom ≫ ν := by
  rw [augmentationIso_hom, vertexIso_hom, select_point]

section Normalization

variable [IsLocallyNoetherian X] [IsLocallyNoetherian X']

/-- Normalize the divisor first, then map into the ambient scheme. -/
abbrev normalizationToAmbient (D : X.IdealSheafData) :=
  divisorNormalization D ≫ D.subschemeι

/-- Étale base change over the ambient scheme, including the closed immersion. -/
theorem normalizationSquare (f : X ⟶ X') [Etale f] (D : X'.IdealSheafData) :
    IsPullback (normalizationToAmbient (D.comap f)) (comapNormalizationMap f D) f
      (normalizationToAmbient D) :=
  (isPullback_comapNormalizationMap f D).flip.paste_horiz (isPullback_comapSubschemeMap f D)

end Normalization
end StackMHS.Boundary.Ordered
