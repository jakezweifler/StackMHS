module

public import StackMHS.Betti.FiniteTransferFrame
public import StackMHS.Betti.FiniteTransferJoint
public import StackMHS.Betti.FiniteTransferSplit
public import StackMHS.Hodge.FiniteTransferDetect
public import StackMHS.Hodge.Scheme

/-!
# Normalized finite étale transfer is a mixed Hodge morphism

The fibers of a proper étale morphism need not have constant cardinality.
Choose a splitting cover through a point of each path component. There
are only finitely many path components by Betti finiteness. Their
pullbacks jointly detect morphisms, and the transfer after each pullback
is an explicit rational linear combination of scheme pullbacks.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Betti
open scoped StackMHS.Betti

namespace StackMHS.Betti.FiniteTransfer

section Frames

variable {S : Scheme.{0}} [IsLocallyNoetherian S] (s : S.pt ℂ)
    {E X : SFT S} (p : E ⟶ X) [IsProper p.hom] [Etale p.hom]

/-- One splitting cover through a chosen point of each path component. -/
def frame (j : ZerothHomotopy (X.pt s)) : Frame s p :=
  (exists_frame s p (ZerothHomotopy.mk_surjective j).choose).choose

theorem frame_covers (x : X.pt s) :
    ∃ j, x ∈ Set.range ((frame s p j).g.an s) := by
  let j := ZerothHomotopy.mk x
  let A := frame s p j
  let y := (ZerothHomotopy.mk_surjective j).choose
  have he : ZerothHomotopy.mk y = ZerothHomotopy.mk x :=
    (ZerothHomotopy.mk_surjective j).choose_spec
  have hj : Joined y x := Quotient.exact he
  have hy : y ∈ Set.range (A.g.an s) := (exists_frame s p y).choose_spec
  have hc : IsClopen (Set.range (A.g.an s)) :=
    ⟨(A.g.hom.isProperMap_an (s := s) A.g.over).isClosedMap.isClosed_range,
      (A.g.hom.isLocalHomeomorph_an (s := s) A.g.over).isOpenMap.isOpen_range⟩
  obtain ⟨γ⟩ := hj
  have h := (hc.preimage γ.continuous).eq_univ ⟨0, by simpa using hy⟩
  have ht : γ 1 ∈ Set.range (A.g.an s) := h.ge (Set.mem_univ 1)
  exact ⟨j, by simpa using ht⟩

theorem frame_detects (i : ℤ) (x : cohom ℚ (X.pt s) i)
    (hx : ∀ j, pullH ℚ ((frame s p j).g.an s) i x = 0) : x = 0 :=
  FiniteCover.joint_injective (fun j => (frame s p j).g.an s)
    (fun j => cover s (frame s p j).g) (frame_covers s p) x hx

end Frames

variable {K : Type} [Field K] (s : K →+* ℂ) {E X : SchFT K}
    (p : E ⟶ X) [IsProper p.hom] [Etale p.hom] (i : ℤ)

/-- The average of pullbacks by the sections in a frame. -/
def framePull (A : Frame (Sp.pt s) p) :
    MHS.Hom (schemeMHS s i E) (schemeMHS s i A.base) :=
  (Fintype.card (Fin A.size) : ℚ)⁻¹ • ∑ j, schemePull s i (A.u j)

theorem framePull_apply (A : Frame (Sp.pt s) p) (x : cohom ℚ (E.pt (Sp.pt s)) i) :
    (schemePull s i A.g).toLinearMap (transferH (Sp.pt s) p i x) =
      (framePull s p i A).toLinearMap x := by
  have h := (cover (Sp.pt s) p).transferH_split (A.g.an (Sp.pt s))
    (fun j => (A.u j).an (Sp.pt s)) (fun j => by rw [← SFT.comp_an, A.over]) A.enumerates x
  change _ = MHS.Hom.toLinearMapₗ (framePull s p i A) x
  rw [framePull, map_smul, map_sum, LinearMap.smul_apply, LinearMap.sum_apply]
  exact h

/-- The normalized transfer as a morphism of mixed Hodge structures. -/
def morphism : MHS.Hom (schemeMHS s i E) (schemeMHS s i X) :=
  MHS.Hom.ofJoint (Y := fun j => MHSCat.of (schemeMHS s i (frame (Sp.pt s) p j).base))
    (transferH (Sp.pt s) p i) (fun j => schemePull s i (frame (Sp.pt s) p j).g)
    (fun j => framePull s p i (frame (Sp.pt s) p j))
    (fun j => framePull_apply s p i (frame (Sp.pt s) p j)) (frame_detects (Sp.pt s) p i)

@[simp] theorem morphism_linear :
    (morphism s p i).toLinearMap = transferH (Sp.pt s) p i := rfl

@[simp] theorem morphism_pull [Surjective p.hom] :
    (morphism s p i).comp (schemePull s i p) = MHS.Hom.id _ :=
  MHS.Hom.ext (LinearMap.ext (transferH_pullH (Sp.pt s) p))

theorem morphism_baseChange {D B : SchFT K} {q : D ⟶ B} [IsProper q.hom] [Etale q.hom]
    {f : D ⟶ E} {g : B ⟶ X} (sq : IsPullback f q p g) :
    (morphism s q i).comp (schemePull s i f) = (schemePull s i g).comp (morphism s p i) :=
  MHS.Hom.ext (LinearMap.ext (transferH_baseChange (Sp.pt s) sq))

end StackMHS.Betti.FiniteTransfer
