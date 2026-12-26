module

public import StackMHS.Weights.Convergence
public import StackMHS.Weights.SpectralObjectCochain

/-!
# Convergence of a finite filtered cochain complex

We use mathlib's `FilteredObject` and number the successive quotients in
*decreasing* order of filtration indices. Thus `gr A p` is the quotient of
steps l−p and l−p−1, where `l` is the number of intervals. If the cohomology
of each quotient vanishes below its column, we get a first-quadrant spectral
sequence. With zero bottom step and exhaustive top step the abutment is the
cohomology of the underlying complex, including its intrinsic weights when
working in the category of mixed Hodge structures and assuming pure rows.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows

universe u

namespace StackMHS.Weights

variable {C : Type*} [Category* C] [Abelian C]

/-- Change the object of an abutment by an isomorphism. The filtration
objects and quotient maps are unchanged. -/
def Abutment.transport {E : CohomologicalSpectralSequenceNat C 1} {n : ℕ} {H H' : C}
    (A : Abutment E n H) (e : H ≅ H') : Abutment E n H' where
  filtration := ⟨A.filtration.toMonoOver ⋙ MonoOver.map e.hom⟩
  bot := A.bot
  top := by
    have := A.top
    change IsIso (A.filtration.ι.app (n + 1) ≫ e.hom)
    infer_instance
  π := A.π
  zero := A.zero
  shortExact := A.shortExact

namespace CochainFiltration

open FiniteTower

variable {I : Type*} [Category* I]

theorem mono (A : FilteredObject (CochainComplex C ℤ) I) ⦃i j : I⦄ (f : i ⟶ j) :
    Mono (A.filtration.diagram.map f) := by
  have h : A.filtration.diagram.map f ≫ A.filtration.ι.app j = A.filtration.ι.app i :=
    (A.filtration.ι.naturality f).trans (Category.comp_id _)
  exact mono_of_mono_fac h

/-- The spectral object attached to a filtered complex and its action on
all filtered chain maps. No strictness assumption on maps is needed. -/
def spectralObjectFunctor :
    FilteredObject (CochainComplex C ℤ) I ⥤ Abelian.SpectralObject C I where
  obj A := CochainTower.spectralObject A.filtration.diagram (mono A)
  map {A B} f := CochainTower.spectralObjectMap (mono A) (mono B) f.natTrans
  map_id A := CochainTower.spectralObjectMap_id (mono A)
  map_comp {A B D} f g :=
    CochainTower.spectralObjectMap_comp (mono A) (mono B) (mono D) f.natTrans g.natTrans

variable {l : ℕ} (A : FilteredObject (CochainComplex C ℤ) (Fin (l + 1)))

/-- The spectral object of the filtered complex. -/
abbrev spectralObject := spectralObjectFunctor.obj A

/-- The actual quotient complex contributing column p. -/
abbrev gr (p : ℤ) := cokernel (A.filtration.diagram.map (columnArrow l p))

/-- Support condition for first-quadrant indexing. This concerns only
cohomology of the l successive quotients. -/
def Supported : Prop :=
  ∀ (p : ℤ), 0 ≤ p → p < l → ∀ (m : ℤ), m < p → IsZero ((gr A p).homology m)

theorem nonnegativeRows (hs : Supported A) : NonnegativeRows (spectralObject A) :=
  ⟨hs⟩

variable (hs : Supported A)

/-- First-quadrant spectral sequence of a finite filtered cochain complex. -/
abbrev sequence : CohomologicalSpectralSequenceNat C 1 :=
  letI := nonnegativeRows A hs
  FiniteTower.sequence (spectralObject A)

/-- The terms on E₁ identify with the cohomology of the successive quotients. -/
def firstPageIso (p q : ℕ) :
    ((sequence A hs).page 1).X (p, q) ≅ (gr A p).homology ((p : ℤ) + q) :=
  letI := nonnegativeRows A hs
  FiniteTower.firstPageIso (spectralObject A) (p, q)

/-- The short exact sequence for two adjacent filtration quotients. -/
abbrev adjacent (p : ℕ) :=
  CochainTower.intervalSequence A.filtration.diagram
    (mk₂ (columnArrow l (p + 1)) (columnArrow l p))

theorem adjacent_shortExact (p : ℕ) : (adjacent A p).ShortExact :=
  CochainTower.intervalSequence_shortExact A.filtration.diagram (mono A) _

/-- The horizontal differential on E₁ is the connecting homomorphism of
the two successive graded pieces and the quotient spanning both. -/
theorem firstPage_d (p q : ℕ) :
    ((sequence A hs).page 1).d (p, q) (p + 1, q) =
      (firstPageIso A hs p q).hom ≫
      (adjacent_shortExact A p).δ (p + q) (p + 1 + q) (by dsimp; omega) ≫
      (firstPageIso A hs (p + 1) q).inv :=
  letI := nonnegativeRows A hs
  FiniteTower.firstPage_d (spectralObject A) p q

variable (hb : IsZero (A.filtration.obj ⊥)) (ht : IsIso (A.filtration.ι.app ⊤))

/-- The full interval quotient is the complex itself. -/
def fullIso : cokernel (A.filtration.diagram.map (lower ⊤)) ≅ A.X :=
  have := cokernel.π_of_zero (hb.eq_of_src (A.filtration.diagram.map (lower ⊤)) 0)
  (asIso (cokernel.π _)).symm ≪≫ asIso (A.filtration.ι.app ⊤)

/-- Identification of the total object with cohomology of the underlying complex. -/
def totalIso (n : ℕ) : total (spectralObject A) n ≅ A.X.homology (n : ℤ) :=
  (HomologicalComplex.homologyFunctor C _ (n : ℤ)).mapIso (fullIso A hb ht)

/-- Convergence to the cohomology of the filtered complex. -/
def abutment (n : ℕ) : Abutment (sequence A hs) n (A.X.homology (n : ℤ)) :=
  letI := nonnegativeRows A hs
  (FiniteTower.abutment (spectralObject A) n).transport (totalIso A hb ht n)

section MixedHodge

variable (M : FilteredObject (CochainComplex MHSCat.{u} ℤ) (Fin (l + 1)))
  (hs : Supported M) (hb : IsZero (M.filtration.obj ⊥)) (ht : IsIso (M.filtration.ι.app ⊤))
  (hp : ∀ p q : ℕ, p < l → ((gr M p).homology ((p : ℤ) + q)).str.IsPure q)

include hp in
/-- Purity of the individual quotient cohomology groups forces all later differentials
to vanish. -/
theorem degenerates : DegeneratesAt (sequence M hs) 2 :=
  letI := nonnegativeRows M hs
  FiniteTower.degenerates (spectralObject M) hp

/-- Weight zero in the cohomology of the underlying complex is computed on E₁. -/
def weightZeroIso (n : ℕ) :
    ((sequence M hs).page 1).homology (n, 0) ≅
      (MHSCat.weight 0).obj (M.X.homology (n : ℤ)) :=
  letI := nonnegativeRows M hs
  (abutment M hs hb ht n).weightZeroIso (FiniteTower.pureRows (spectralObject M) hp)

/-- The intrinsic graded piece of weight q is computed by cohomology on row q. -/
def grWeightIso (n q : ℕ) (hq : q ≤ n) :
    ((sequence M hs).page 1).homology (diagonal n q) ≅
      (MHSCat.grWeight q).obj (M.X.homology (n : ℤ)) :=
  letI := nonnegativeRows M hs
  (abutment M hs hb ht n).grWeightIso (FiniteTower.pureRows (spectralObject M) hp) q hq

end MixedHodge

end CochainFiltration

end StackMHS.Weights
