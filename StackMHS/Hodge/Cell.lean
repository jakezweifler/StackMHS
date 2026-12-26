module

public import StackMHS.Hodge.GeometricWeight
public import StackMHS.Hodge.Deligne.Mixed
public import StackMHS.Hodge.Category

/-!
# Rational mixed Hodge structures from the geometric comparison

Assume the geometric comparison and opposition theorem `Geo.Mixed` in this
module. Its applications here are separate from its proof. For a finite
formal complex of separated finite-type schemes over a field embedded in ℂ,
the Hodge steps on complex Betti cohomology transfer across the canonical
coefficient comparison. The result is a rational MHS on Betti cohomology,
with functorial pullbacks and connecting maps. No further choice of a basis,
an independent conjugate filtration or an isomorphism on cohomology is used.
-/

-- The geometric theorem is an explicit input to this layer.
set_option linter.concreteInstances false

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite OAI.NumberTheory.Transcendence
open scoped TensorProduct

namespace StackMHS.Betti

variable {K L : Type} [Field K] [Field L] [Geo.Mixed]
  (X : Cell (SchFT K)) (s : K →+* ℂ) (i : ℤ)

/-- Betti cohomology with the rational structure from geometric opposition. -/
def cellMHS : MHS (X.HB (Sp.pt s) ℚ i) :=
  ofOpposedHB X (Sp.pt s) i (X.W s ℚ i) (X.F s i) (by
    simp only [Cell.span_castB_W]
    exact X.isOpposed s i)

@[simp] theorem cellMHS_W (n : ℤ) :
    (cellMHS X s i).W n = X.W s ℚ i n := rfl

theorem cellMHS_F (p : ℤ) :
    (cellMHS X s i).F p = (X.F s i p).comap (complexifyHB X (Sp.pt s) i).toLinearMap :=
  rfl

theorem cellMHS_G (p : ℤ) :
    (cellMHS X s i).G p = (X.barF s i p).comap (complexifyHB X (Sp.pt s) i).toLinearMap := by
  ext x
  change complexifyHB X (Sp.pt s) i (conjC _ x) ∈ X.F s i p ↔
    X.coeffB (Sp.pt s) i (starRingEnd ℂ) (complexifyHB X (Sp.pt s) i x) ∈ X.F s i p
  rw [complexifyHB_conj]

theorem map_cellMHS_F (p : ℤ) :
    ((cellMHS X s i).F p).map (complexifyHB X (Sp.pt s) i).toLinearMap = X.F s i p := by
  rw [cellMHS_F, Submodule.map_comap_eq_of_surjective (complexifyHB X (Sp.pt s) i).surjective]

variable {X} {Y : Cell (SchFT K)} {Z : Cell (SchFT L)} {t : L →+* ℂ} {j : ℤ}

/-- Lift a rational map using a compatible complex representative. -/
def cellMap (f : X.HB (Sp.pt s) ℚ i →ₗ[ℚ] Z.HB (Sp.pt t) ℚ j)
    (g : X.HB (Sp.pt s) ℂ i →ₗ[ℂ] Z.HB (Sp.pt t) ℂ j)
    (hc : ∀ x, complexifyHB Z (Sp.pt t) j (f.baseChange ℂ x) = g (complexifyHB X (Sp.pt s) i x))
    (hw : Filtered.Preserves (X.W s ℚ i) (Z.W t ℚ j) f)
    (hf : ∀ p, (X.F s i p).map g ≤ Z.F t j p) :
    MHS.Hom (cellMHS X s i) (cellMHS Z t j) where
  toLinearMap := f
  mapW := hw
  mapF p := by
    rw [cellMHS_F, cellMHS_F, Submodule.map_le_iff_le_comap]
    intro x hx
    change complexifyHB Z (Sp.pt t) j (f.baseChange ℂ x) ∈ Z.F t j p
    rw [hc]
    exact hf p ⟨_, hx, rfl⟩

/-- Pullback by a morphism of cells. -/
def cellPull (f : X ⟶ Y) : MHS.Hom (cellMHS Y s i) (cellMHS X s i) :=
  cellMap s i (Cell.pullB (Sp.pt s) ℚ i f) (Cell.pullB (Sp.pt s) ℂ i f)
    (complexifyHB_pullB (Sp.pt s) i f) (preserves_pullB s i f)
    (Cell.mapsHodge_pullB s i f).mapF

/-- The cone boundary in cohomology, as a morphism of MHS. -/
def cellDelta (f : X ⟶ Y) (h : i + 1 = j) :
    MHS.Hom (cellMHS X s i) (cellMHS (Cell.cone f) s j) :=
  cellMap s i (Cell.δB (Sp.pt s) ℚ f h) (Cell.δB (Sp.pt s) ℂ f h)
    (complexifyHB_δB (Sp.pt s) i f h) (preserves_δB s i f h)
    (Cell.mapsHodge_δB s f h).mapF

/-- Pullback across a field extension compatible with the embeddings in ℂ. -/
def cellPullAlong {σ : K →+* L} (h : t.comp σ = s) (f : Cell.Along Z X (Sp.map σ)) :
    MHS.Hom (cellMHS X s i) (cellMHS Z t i) :=
  cellMap s i (f.pullB ℚ i (Geo.hol_pt_comp h)) (f.pullB ℂ i (Geo.hol_pt_comp h))
    (complexifyHB_along (Geo.hol_pt_comp h) f)
    (fun _ => Submodule.map_le_iff_le_comap.mpr fun _ => f.pullB_mem_W _)
    (f.mapsHodge_pullB i h).mapF

@[simp] theorem cellPull_toLinearMap (f : X ⟶ Y) :
    (cellPull s i f).toLinearMap = Cell.pullB (Sp.pt s) ℚ i f := rfl

@[simp] theorem cellDelta_toLinearMap (f : X ⟶ Y) (h : i + 1 = j) :
    (cellDelta s i f h).toLinearMap = Cell.δB (Sp.pt s) ℚ f h := rfl

/-- Contravariant rational Betti cohomology with its geometric MHS. -/
def cellFunctor : (Cell (SchFT K))ᵒᵖ ⥤ MHSCat.{0} where
  obj X := MHSCat.of (cellMHS X.unop s i)
  map f := MHSCat.ofHom (cellPull s i f.unop)
  map_id _ := MHSCat.hom_ext (Cell.pullS_id (SFT.anFunctor (Sp.pt s)) ℚ i)
  map_comp f g := MHSCat.hom_ext (Cell.pullS_comp (SFT.anFunctor (Sp.pt s)) ℚ i g.unop f.unop)

instance : (cellFunctor s i).Additive where
  map_add {_ _ f g} := MHSCat.hom_ext (Cell.pullS_add (SFT.anFunctor (Sp.pt s)) ℚ i f.unop g.unop)

end StackMHS.Betti
