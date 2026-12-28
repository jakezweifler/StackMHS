module

public import StackMHS.Betti.DisjointUnion
public import StackMHS.Descent.SimplicialBetti

/-!
# Simplicial Betti cohomology of clopen decompositions

A disjoint cover at each level by the images of finitely many simplicial
clopen immersions gives a product decomposition on stable cohomology.
We glue singular cochains independently in each bidegree. Injectivity
of restriction then detects cycles and boundaries for the total differential.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Betti
open StackMHS.Boundary.ClosedCover StackMHS.Descent
open scoped Simplicial Function

namespace StackMHS.SimplicialClopen

variable {S : Scheme.{0}} {ι : Type} [Finite ι] (s : S.pt ℂ)
    {A : Type} [AddCommGroup A] {i : ℤ}

section Single
variable {X : SFT S} {Y : ι → SFT S} (f : ∀ k, Y k ⟶ X)
    [∀ k, IsOpenImmersion (f k).hom] [∀ k, IsClosedImmersion (f k).hom]
    (hd : Pairwise (Disjoint on fun k => Set.range (f k).hom))
    (hc : (⋃ k, Set.range (f k).hom) = Set.univ)

include hc in
omit [Finite ι] in
theorem zero_single (x : (cochain A (X.pt s)).E i)
    (h : ∀ k, (pull A ((f k).an s)).f i x = 0) : x = 0 := by
  cases i with
  | negSucc _ => exact Subsingleton.elim _ _
  | ofNat n =>
    refine Betti.eval_ext n rfl fun t => ?_
    let a := (X.π.anSupport s).comp t
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hc.ge (Set.mem_univ (a (vertex 0))))
    have cl : IsClopen (Set.range (f k).hom) :=
      ⟨(f k).hom.isClosedEmbedding.isClosed_range, (f k).hom.isOpenEmbedding.isOpen_range⟩
    have ht := (cl.preimage a.continuous).eq_univ ⟨vertex 0, hk⟩
    exact (vanish_iff s _ n x).mp ((res_zero_iff _).mp (h k)) t
      (fun x => ht.ge (Set.mem_univ x))

include hd in
omit [∀ k, IsOpenImmersion (f k).hom] in
theorem glue_single (x : ∀ k, (cochain A ((Y k).pt s)).E i) :
    ∃ y : (cochain A (X.pt s)).E i, ∀ k, (pull A ((f k).an s)).f i y = x k := by
  classical
  let := Fintype.ofFinite ι
  choose b hb hz using fun k => extend (s := s) (f k) (x k)
  refine ⟨∑ k, b k, fun k => ?_⟩
  rw [map_sum, Finset.sum_eq_single k]
  · exact hb k
  · intro l _ hl
    apply (res_zero_iff (f k)).mpr
    apply hz l
    cases i with
    | negSucc _ => exact Subsingleton.elim _ _
    | ofNat n =>
      rw [vanish_iff]
      intro t ht
      exact (Set.disjoint_left.mp (hd hl) ⟨(t (vertex 0)).val.support, rfl⟩
        (ht (vertex 0))).elim
  · simp

end Single

open SimplicialCell SimplicialBetti

variable {X : SimplicialObject (SFT S)} {Y : ι → SimplicialObject (SFT S)}
    (f : ∀ k, Y k ⟶ X) [∀ k j, IsOpenImmersion ((f k).app j).hom]
    [∀ k j, IsClosedImmersion ((f k).app j).hom]
    (hd : ∀ j, Pairwise (Disjoint on fun k => Set.range ((f k).app j).hom))
    (hc : ∀ j, (⋃ k, Set.range ((f k).app j).hom) = Set.univ)

abbrev total (X : SimplicialObject (SFT S)) (A : Type) [AddCommGroup A] (n : ℕ) :=
  (obj n X).CS (SFT.anFunctor s) A

variable {n : ℕ}

abbrev restriction (A : Type) [AddCommGroup A] (n : ℕ) (k : ι) :=
  Cell.pull (via (SFT.anFunctor s) A) (SimplicialCell.map n (f k))

include hc in
omit [Finite ι] in
theorem total_zero (x : (total s X A n).E i)
    (h : ∀ k, (restriction s f A n k).f i x = 0) : x = 0 := by
  apply Cell.coh_ext
  intro j q
  apply zero_single s (fun k => (f k).app (op ⦋j.val⦌)) (hc _)
  intro k
  exact (val_pull_map (via (SFT.anFunctor s) A) n (f k) x j q).symm.trans
    (congrArg (fun z => z.val j q) (h k))

include hd in
omit [∀ k j, IsOpenImmersion ((f k).app j).hom] in
theorem total_glue (x : ∀ k, (total s (Y k) A n).E i) :
    ∃ y : (total s X A n).E i, ∀ k, (restriction s f A n k).f i y = x k := by
  classical
  choose b hb using fun (j : Fin (n+1)) (q : ℤ) =>
    glue_single s (fun k => (f k).app (op ⦋j.val⦌)) (hd _) (fun k => (x k).val j q)
  let y : (total s X A n).E i := {
    val j q := if (obj n X).deg j + q = i then b j q else 0
    supp j q h := ite_eq_right h }
  refine ⟨y, fun k => ?_⟩
  apply Cell.coh_ext'
  intro j q h
  rw [restriction, val_pull_map]
  change (pull A (((f k).app (op ⦋j.val⦌)).an s)).f q (y.val j q) = _
  dsimp only [y]
  erw [ite_eq_left (show (obj n X).deg j + q = i from h)]
  exact hb j q k

include hd hc

theorem cohomology_zero (x : (total s X A n).H i)
    (h : ∀ k, (restriction s f A n k).H i x = 0) : x = 0 := by
  obtain ⟨a, ha, rfl⟩ := Cx.cl_surj x
  rw [Cx.cl_eq_zero ha]
  simp only [Cx.Hom.H_cl _ ha, Cx.cl_eq_zero (ha.map _)] at h
  choose b eb using fun k => (h k).exists_d_eq (sub_add_cancel i 1)
  obtain ⟨c, hc'⟩ := total_glue s f hd b
  refine ⟨c, sub_eq_zero.mp (total_zero s f hc _ ?_)⟩
  intro k
  rw [map_sub, ← Cx.Hom.comm, hc', eb, sub_self]

/-- A disjoint clopen simplicial cover gives a product decomposition at any cutoff. -/
def cohomologyEquiv (R : Type) [Ring R] (i : ℤ) :
    HB s R X i ≃ₗ[R] ∀ k, HB s R (Y k) i := by
  let φ := LinearMap.pi (fun k => pullB s R i (f k))
  apply LinearEquiv.ofBijective φ
  constructor
  · intro x y e
    apply sub_eq_zero.mp
    refine cohomology_zero s f hd hc (n := stableLevel 0 i) (A := R) (i := i) _ ?_
    intro k
    rw [map_sub, sub_eq_zero]
    exact congrFun e k
  · intro x
    let n := stableLevel 0 i
    choose a ha ea using fun k => Cx.cl_surj (x k)
    obtain ⟨b, hb⟩ := total_glue s f hd (n := n) (A := R) (i := i) a
    have hz : (total s X R n).Cycle b := by
      apply total_zero s f hc
      intro k
      rw [← Cx.Hom.comm, hb]
      exact ha k
    refine ⟨(total s X R n).cl b, funext fun k => ?_⟩
    change (restriction s f R n k).H i ((total s X R n).cl b) = _
    rw [Cx.Hom.H_cl _ hz, hb, ea]

@[simp] theorem cohomologyEquiv_apply (R : Type) [Ring R] (i : ℤ) (x : HB s R X i) (k : ι) :
    cohomologyEquiv s f hd hc R i x k = pullB s R i (f k) x := rfl

end StackMHS.SimplicialClopen
