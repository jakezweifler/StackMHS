module

public import StackMHS.Duality.GermNaturalityCech

/-!
# Pullback from a simplicial diagram to a scheme via an étale cover

The ordinary map is recovered on the covering scheme by evaluating an
invariant cochain on vertices. For a pair, surjectivity of the closed
cover and étaleness of the ambient cover suffice to descend vanishing.
The maps on Betti groups agree with pullback in mixed Hodge structures
along the given simplicial map followed by inverse Čech descent.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Betti
open StackMHS.Descent StackMHS.Descent.Groupoid
open scoped Simplicial

namespace StackMHS.Betti.GermSum.Naturality.Cech

variable {K : Type} [Field K] (t : K →+* ℂ) {V Y T B : SchFT K}
    (p : V ⟶ Y) [Etale p.hom] [Surjective p.hom]

local notation "s" => Sp.pt t

abbrev R := nerve (G p)

def ordinaryDescent : invariant s (R p) ⟶ₖ cochains (Y.pt s) :=
  have : MetrizableSpace (Y.pt s) := (AnRegular.assembled.regular _ s).metrizable
  descend (vertex s (augmented p)) (vertex_localHomeo s p) (vertex_surj s p)
    (drop s (R p) 0) (tip s (R p)) (drop_localHomeo s p) (comm s p) (lifts s p)
    (rows s (R p)).ι fun _ x => (Sections.mem_fixed _ _ _).mp
      ((mem_rows _ _ _).mp ((rows s (R p)).val_mem x))

theorem ordinaryDescent_vertex (i : ℤ) (x : (invariant s (R p)).E i) :
    (pull (vertex s (augmented p))).f i ((ordinaryDescent t p).f i x) =
      (rows s (R p)).val x := by
  unfold ordinaryDescent
  exact pull_descend _ _ _ _ _ _ _ _ _ _ _ _

variable {X : SimplicialObject (SchFT K)} (f : R p ⟶ X)

abbrev ordinaryPull := (ordinaryDescent t p).comp (invPull s f)

theorem ordinaryPull_vertex (i : ℤ) (x : (invariant s X).E i) :
    (pull (vertex s (augmented p))).f i ((ordinaryPull t p f).f i x) =
      (pull (atLevel s f 0)).f i ((rows s X).val x) :=
  ordinaryDescent_vertex t p i ((invPull s f).f i x)

def ordinaryIso (i : ℤ) :
    MHSCat.of (singularMHS t i Y) ≅ (simplicialFunctor t i).obj (op (R p)) :=
  have := isIso_augmentationMap t i p
  (singleIso t i Y).symm ≪≫ asIso (augmentationMap t i (augmented p))

def ordinaryMHS (i : ℤ) :
    (simplicialFunctor t i).obj (op X) ⟶ MHSCat.of (singularMHS t i Y) :=
  (simplicialFunctor t i).map f.op ≫ (ordinaryIso t p i).inv

theorem ordinaryMHS_apply (i : ℤ) (x : (invariant s X).H i) :
    MHSCat.hom (ordinaryMHS t p f i) (toOrdinary s X i x) =
      Zone.allEquiv.symm ((ordinaryPull t p f).H i x) := by
  let v := Zone.allEquiv.symm ((ordinaryPull t p f).H i x)
  have h : MHSCat.hom (ordinaryIso t p i).hom v =
      SimplicialBetti.comparisonS (SFT.anFunctor s) ℚ i (augmented p) v :=
    congrArg (MHSCat.hom (augmentationMap t i (augmented p)))
      ((cellMHS (Cell.single Y) t i).transportFrom_apply (Cell.singleB s ℚ i Y) v)
  have e := ordinary_augmentation s (augmented p) (invPull s f) (ordinaryPull t p f)
    (ordinaryPull_vertex t p f) i x
  have k := (h.trans e).trans (toOrdinary_natural s f i x).symm
  change MHSCat.hom (ordinaryIso t p i).inv
    (SimplicialBetti.pullB s ℚ i f (toOrdinary s X i x)) = v
  rw [← k]
  exact DFunLike.congr_fun (congrArg (fun u => (MHSCat.hom u).toLinearMap)
    (ordinaryIso t p i).hom_inv_id) v

variable (q : T ⟶ B) [Etale q.hom] [Surjective q.hom]
    (a : T ⟶ V) (b : B ⟶ Y) (w : q ≫ b = a ≫ p)

abbrev pair : SimplicialPair.Augmented K := Arrow.mk (augmentedMap q p a b w)
abbrev P := resolution (pair p q a b w)

def relativeAmbient :
    Relative.invariant s (P p q a b w) ⟶ₖ invariant s (R p) :=
  (rows s (R p)).lift (relVal s (P p q a b w)) fun _ x =>
    (mem_rows s (R p) _).mpr ((mem_relativeRows s (P p q a b w) _).mp
      ((relativeRows s (P p q a b w)).val_mem x))

abbrev ambientPull := (ordinaryDescent t p).comp (relativeAmbient t p q a b w)

omit [Etale q.hom] [Surjective q.hom] in
theorem ambientPull_vertex (i : ℤ) (x : (Relative.invariant s (P p q a b w)).E i) :
    (pull (vertex s (augmented p))).f i ((ambientPull t p q a b w).f i x) =
      (relVal s (P p q a b w)).f i x :=
  ordinaryDescent_vertex t p i ((relativeAmbient t p q a b w).f i x)

omit [Etale q.hom] in
theorem ambientPull_vanishes (i : ℤ) (x : (Relative.invariant s (P p q a b w)).E i) :
    (ambientPull t p q a b w).f i x ∈ vanishing (Set.range (b.an s)) i := by
  apply (mem_vanishing _ _).mpr
  rintro _ ⟨z,rfl⟩
  obtain ⟨u,rfl⟩ := vertex_surj s q z
  let v := atLevel s (P p q a b w).hom 0 u
  have e : vertex s (augmented p) v = b.an s (vertex s (augmented q) u) :=
    DFunLike.congr_fun (SFT.an_comm s
      (congrArg (fun h => h.app (op ⦋0⦌)) (comm_augmentation q p a b w))) u
  rw [← branch_pull _ (vertex_localHomeo s p) v e, ambientPull_vertex]
  have h := (relativeVertex s (P p q a b w)).val_mem
    ((relativeRows s (P p q a b w)).val x)
  exact (congrArg _ ((mem_vanishing _ _).mp h v ⟨u,rfl⟩)).trans (map_zero _)

def relativeDescent :
    Relative.invariant s (P p q a b w) ⟶ₖ (vanishing (Set.range (b.an s))).cx :=
  (vanishing _).lift (ambientPull t p q a b w) (ambientPull_vanishes t p q a b w)

variable {Q : SimplicialPair.Pair K} (u : P p q a b w ⟶ Q)

abbrev relativePull := (relativeDescent t p q a b w).comp (relPull s u)

omit [Etale q.hom] in
theorem relativePull_vertex (i : ℤ) (x : (Relative.invariant s Q).E i) :
    (pull (vertex s (augmented p))).f i
      ((vanishing _).val ((relativePull t p q a b w u).f i x)) =
      (pull (atLevel s u.right 0)).f i ((relVal s Q).f i x) :=
  ambientPull_vertex t p q a b w i ((relPull s u).f i x)

def relativeIso (i : ℤ) :
    MHSCat.of (relativeMHS t i b) ≅ (SimplicialPair.cohomology t i).obj (op (P p q a b w)) :=
  have h := SimplicialPair.comparison_isIso t i (pair p q a b w)
    (isIso_augmentationMap t (i-1) p) (isIso_augmentationMap t (i-1) q)
    (isIso_augmentationMap t i p) (isIso_augmentationMap t i q)
  @asIso _ _ _ _ ((SimplicialPair.comparison t i).app (op (pair p q a b w))) h

def relativeMHSMap (i : ℤ) :
    (SimplicialPair.cohomology t i).obj (op Q) ⟶ MHSCat.of (relativeMHS t i b) :=
  (SimplicialPair.cohomology t i).map u.op ≫ (relativeIso t p q a b w i).inv

theorem relativeMHSMap_apply (i : ℤ) (x : (Relative.invariant s Q).H i) :
    MHSCat.hom (relativeMHSMap t p q a b w u i) (toPair t Q i x) =
      (Zone.relEquiv (b.an s)).symm ((toRelative _).H i ((relativePull t p q a b w u).H i x)) := by
  let e := relativeIso t p q a b w i
  let y := (Zone.relEquiv (b.an s)).symm
    ((toRelative _).H i ((relativePull t p q a b w u).H i x))
  have h := relative_augmentation t (pair p q a b w) (relPull s u)
    (relativePull t p q a b w u) (relativePull_vertex t p q a b w u) i x
  have k := h.trans (toPair_natural t u i x).symm
  change MHSCat.hom e.inv (MHSCat.hom ((SimplicialPair.cohomology t i).map u.op)
    (toPair t Q i x)) = y
  rw [← k]
  exact DFunLike.congr_fun (congrArg (fun v => (MHSCat.hom v).toLinearMap) e.hom_inv_id) y

end StackMHS.Betti.GermSum.Naturality.Cech
