module

public import StackMHS.Boundary.AtlasCoefficientsLoci
public import StackMHS.Boundary.AtlasCoefficientsPull

/-!
# A simplicial clopen decomposition of the full branch spaces

Each chart uses the same labels: the distinct open and the pieces of
the repeated locus indexed by the first repeated pair. The partition
respects the atlas simplicial maps. On every repeated piece a fixed
transposition acts as the identity on the scheme, hence in all degrees
of cohomology.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite Stacks.Divisors
open scoped Simplicial Function

namespace StackMHS.Boundary.NCAtlas

open Ordered

variable {K : Type} [Field K] (A : NCAtlas (Sp K))
    [IsSFT A.groupoid.objects.hom] [IsSFT A.groupoid.arrows.hom] {m n : ℕ}

scoped instance unramified_branchAt (i : SimplexCategoryᵒᵖ) : Unramified (A.branchAt i) := by
  have := (NCStrata.normalization (A.ideal i) (A.ideal_nc i)).2.1
  exact unramified_divisorNormalizationToAmbient _

/-- Identify the underlying schemes with actual powers in all arities. -/
def arityIso : (n : ℕ) → (i : SimplexCategoryᵒᵖ) →
    ((A.fullLevel n).obj i).X ≅ fibrePower (A.branchAt i) n
  | 0, _ => Iso.refl _
  | n + 1, i => A.powerIso (op ⦋n⦌) i

@[reassoc] theorem arityIso_chart (n : ℕ)
    {i j : SimplexCategoryᵒᵖ} (f : i ⟶ j) :
    ((A.fullLevel n).map f).hom ≫ (A.arityIso n j).hom =
      (A.arityIso n i).hom ≫ fibrePowerBaseChangeMap (A.transitionSquare f) n := by
  cases n with
  | zero =>
    change (A.ambient.map f).hom ≫ 𝟙 _ = 𝟙 _ ≫ (A.ambient.map f).hom
    rw [Category.comp_id, Category.id_comp]
  | succ n => exact A.powerIso_chart (op ⦋n⦌) f

@[reassoc] theorem arityIso_pull (f : Fin m → Fin n) (i : SimplexCategoryᵒᵖ) :
    ((A.fullPull f).app i).hom ≫ (A.arityIso m i).hom =
      (A.arityIso n i).hom ≫ powerMap (A.branchAt i) f := by
  cases m with
  | zero =>
    have hp : powerMap (A.branchAt i) f = fibrePowerProj (A.branchAt i) n := by
      simpa only [show fibrePowerProj (A.branchAt i) 0 = 𝟙 _ from rfl, Category.comp_id]
        using powerMap_proj (A.branchAt i) f
    rw [hp]
    cases n with
    | zero => rfl
    | succ n =>
      change ((A.toAmbient (op ⦋n⦌)).app i).hom ≫ 𝟙 _ = _
      rw [Category.comp_id]
      exact (A.powerIso_proj (op ⦋n⦌) i).symm
  | succ m =>
    cases n with
    | zero => exact Fin.elim0 (f 0)
    | succ n => exact A.powerIso_fullPull f i

/-- The clopen belonging to a single label of the simplicial partition. -/
def pieceOpen (n : ℕ) (d : Option (PairIndex n)) (i : SimplexCategoryᵒᵖ) :
    ((A.fullLevel n).obj i).X.Opens :=
  ⟨(A.arityIso n i).hom ⁻¹' pieceSet (A.branchAt i) n d,
    (pieceSet_clopen _ _ _).isOpen.preimage (A.arityIso n i).hom.continuous⟩

theorem pieceOpen_chart (n : ℕ) (d : Option (PairIndex n))
    {i j : SimplexCategoryᵒᵖ} (f : i ⟶ j) :
    A.pieceOpen n d i = ((A.fullLevel n).map f).hom ⁻¹ᵁ A.pieceOpen n d j := by
  ext x
  change (A.arityIso n i).hom x ∈ pieceSet (A.branchAt i) n d ↔
    (A.arityIso n j).hom (((A.fullLevel n).map f).hom x) ∈ pieceSet (A.branchAt j) n d
  rw [pieceSet_baseChange (A.transitionSquare f) n d, Set.mem_preimage,
    ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, arityIso_chart]

/-- A full simplicial subscheme for one label, possibly empty. -/
def piece (n : ℕ) (d : Option (PairIndex n)) : SimplicialObject (SchFT K) where
  obj i := ((A.fullLevel n).obj i).openSub (A.pieceOpen n d i)
  map f := ((A.fullLevel n).map f).openSub _ _ (A.pieceOpen_chart n d f).le
  map_id i := by
    rw [← cancel_mono (((A.fullLevel n).obj i).openImm (A.pieceOpen n d i)),
      SFT.Hom.openSub_imm, Category.id_comp, (A.fullLevel n).map_id, Category.comp_id]
  map_comp f g := by
    rw [← cancel_mono (((A.fullLevel n).obj _).openImm (A.pieceOpen n d _)),
      SFT.Hom.openSub_imm, Category.assoc, SFT.Hom.openSub_imm, SFT.Hom.openSub_imm_assoc,
      (A.fullLevel n).map_comp]

def pieceIncl (n : ℕ) (d : Option (PairIndex n)) : A.piece n d ⟶ A.fullLevel n where
  app i := ((A.fullLevel n).obj i).openImm (A.pieceOpen n d i)
  naturality _ _ _ := SFT.Hom.openSub_imm ..

/-- Ordered distinct tuples on the normalization resolution. -/
abbrev distinctLevel (n : ℕ) := A.piece n none

abbrev distinctIncl (n : ℕ) : A.distinctLevel n ⟶ A.fullLevel n := A.pieceIncl n none

theorem piece_range (n : ℕ) (d : Option (PairIndex n)) (i : SimplexCategoryᵒᵖ) :
    Set.range ((A.pieceIncl n d).app i).hom =
      (A.arityIso n i).hom ⁻¹' pieceSet (A.branchAt i) n d :=
  Scheme.Opens.range_ι (A.pieceOpen n d i)

scoped instance piece_open (n : ℕ) (d : Option (PairIndex n)) (i : SimplexCategoryᵒᵖ) :
    IsOpenImmersion ((A.pieceIncl n d).app i).hom :=
  inferInstanceAs (IsOpenImmersion (A.pieceOpen n d i).ι)

scoped instance piece_closed (n : ℕ) (d : Option (PairIndex n)) (i : SimplexCategoryᵒᵖ) :
    IsClosedImmersion ((A.pieceIncl n d).app i).hom := by
  apply IsClosedImmersion.of_isPreimmersion
  rw [piece_range]
  exact (pieceSet_clopen _ _ _).isClosed.preimage (A.arityIso n i).hom.continuous

theorem piece_disjoint (n : ℕ) (i : SimplexCategoryᵒᵖ) :
    Pairwise (Disjoint on fun d => Set.range ((A.pieceIncl n d).app i).hom) := by
  intro d e h
  change Disjoint (Set.range _) (Set.range _)
  rw [piece_range, piece_range]
  exact (pieceSet_disjoint _ n h).preimage _

theorem piece_cover (n : ℕ) (i : SimplexCategoryᵒᵖ) :
    ⋃ d, Set.range ((A.pieceIncl n d).app i).hom = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨d, hd⟩ := exists_mem_pieceSet (A.branchAt i) n ((A.arityIso n i).hom x)
  exact Set.mem_iUnion.mpr ⟨d, by rw [piece_range]; exact hd⟩

/-- The chosen transposition acts trivially on this entire simplicial piece. -/
theorem piece_swap (n : ℕ) (d : PairIndex n) :
    A.pieceIncl n (some d) ≫ A.fullPull (Equiv.swap d.val.1 d.val.2).symm =
      A.pieceIncl n (some d) := by
  apply NatTrans.ext
  funext i
  apply SFT.Hom.ext
  rw [NatTrans.comp_app, SFT.comp_hom, ← cancel_mono (A.arityIso n i).hom,
    Category.assoc, arityIso_pull, ← Category.assoc]
  let U := repeatOpen (A.branchAt i) d.val.1 d.val.2
  let f := ((A.pieceIncl n (some d)).app i).hom ≫ (A.arityIso n i).hom
  have h : Set.range f ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    exact ((mem_pieceSet_some (A.branchAt i) d _).mp x.property).1
  change f ≫ powerMap (A.branchAt i) _ = f
  rw [← IsOpenImmersion.lift_fac U.ι f h, Category.assoc]
  exact congrArg (IsOpenImmersion.lift U.ι f h ≫ ·) (repeatOpen_swap (A.branchAt i) _ _)

end StackMHS.Boundary.NCAtlas
