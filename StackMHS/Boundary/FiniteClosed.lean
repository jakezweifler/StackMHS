module

public import StackMHS.Boundary.ClosedKernel

/-!
# Acyclicity on a finite closed cover

For an arbitrary finite family of closed sets covering a separated scheme
of finite type, any singular cocycle on its analytic fiber which vanishes
on each set admits a primitive with the same property. Coefficients may
be any abelian group.

In the induction, first find a primitive on the union of the preceding
pieces. Its restriction to the intersection with the last piece is a
cycle. The induction hypothesis on that intersection, in one degree lower,
allows us to correct the primitive before extending by zero. The binary
proper-excision argument then supplies the remaining correction.
-/

set_option linter.concreteInstances false

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Betti

namespace StackMHS.Boundary.ClosedCover

variable {S : Scheme.{0}} {Z : SFT S} (s : S.pt ℂ)
  {A : Type} [AddCommGroup A] {i j : ℤ} {ι : Type*}

/-- Acyclicity of the common kernel of the restrictions, with the degree
of the primitive made explicit. -/
def AcyclicOn (A : Type) [AddCommGroup A] (F : Finset ι) (U : ι → Set Z.X) : Prop :=
  ∀ ⦃i j : ℤ⦄ (e : i + 1 = j) (x : (complex s A Z).E j), (complex s A Z).Cycle x →
    (∀ k ∈ F, Vanish s (U k) x) →
    ∃ y : (complex s A Z).E i, (complex s A Z).d e y = x ∧ ∀ k ∈ F, Vanish s (U k) y

section Step

variable (C : BinaryClosedCover Z) (F : Finset ι) (U : ι → Set Z.X)
  (left : AcyclicOn s A F (fun k => C.leftIn.hom ⁻¹' U k))
  (overlap : AcyclicOn s A F (fun k => C.toLeft.hom ⁻¹' (C.leftIn.hom ⁻¹' U k)))

include left overlap in
/-- Restrict to the left, solve there, then correct by a coboundary so
that the primitive vanishes on the right-hand overlap. -/
theorem adjusted (e : i + 1 = j) (x : (complex s A Z).E j) (hx : (complex s A Z).Cycle x)
    (hu : ∀ k ∈ F, Vanish s (U k) x) (hr : Vanish s (Set.range C.rightIn.hom) x) :
    ∃ y : (complex s A C.left).E i,
      (complex s A C.left).d e y = (res s A C.leftIn).f j x ∧
      Vanish s (Set.range C.toLeft.hom) y ∧
      ∀ k ∈ F, Vanish s (C.leftIn.hom ⁻¹' U k) y := by
  obtain ⟨p, hp, hpU⟩ := left e _ (hx.map (res s A C.leftIn))
    (fun k hk => (hu k hk).res C.leftIn)
  have hcy : (complex s A C.overlap).Cycle ((res s A C.toLeft).f i p) := by
    rw [Cx.cycle_iff e, Cx.Hom.comm, hp, res_zero_iff, ← C.preimage_left]
    exact hr.res _
  obtain ⟨q, hq, hqU⟩ := overlap (sub_add_cancel i 1) _ hcy
    (fun k hk => (hpU k hk).res C.toLeft)
  obtain ⟨a, ha, haU⟩ := extend C.toLeft q
  refine ⟨p - (complex s A C.left).d (sub_add_cancel i 1) a, ?_, ?_, ?_⟩
  · rw [map_sub, hp, (Cx.cycle_d _ _).d_zero e, sub_zero]
  · rw [← res_zero_iff, map_sub, ← Cx.Hom.comm, ha, hq, sub_self]
  · exact fun k hk => (hpU k hk).sub ((haU _ (hqU k hk)).differential _)

include left overlap in
/-- Solve simultaneously for the preceding pieces and the last one. -/
theorem step [BettiExcision] (hL : ∀ k ∈ F, U k ⊆ Set.range C.leftIn.hom)
    (e : i + 1 = j) (x : (complex s A Z).E j) (hx : (complex s A Z).Cycle x)
    (hu : ∀ k ∈ F, Vanish s (U k) x) (hr : Vanish s (Set.range C.rightIn.hom) x) :
    ∃ y : (complex s A Z).E i, (complex s A Z).d e y = x ∧
      Vanish s (Set.range C.rightIn.hom) y ∧ ∀ k ∈ F, Vanish s (U k) y := by
  obtain ⟨p, hp, hpR, hpU⟩ := adjusted s C F U left overlap e x hx hu hr
  obtain ⟨a, ha, haU⟩ := extend C.leftIn p
  have haR : Vanish s (Set.range C.rightIn.hom) a := haU _ (by rwa [C.preimage_left])
  have hl : (res s A C.leftIn).f j (x - (complex s A Z).d e a) = 0 := by
    rw [map_sub, ← Cx.Hom.comm, ha, hp, sub_self]
  obtain ⟨b, hb, hbL, hbR⟩ := C.joint_primitive s e _ (hx.sub (Cx.cycle_d _ _)) hl
    ((res_zero_iff C.rightIn).mpr (hr.sub (haR.differential e)))
  refine ⟨b + a, by rw [map_add, hb, sub_add_cancel], ?_, ?_⟩
  · exact ((res_zero_iff C.rightIn).mp hbR).add haR
  · intro k hk
    exact (((res_zero_iff C.leftIn).mp hbL).mono (hL k hk)).add (haU _ (hpU k hk))

end Step

variable [BettiExcision]

/-- Descent's kernel-acyclicity condition for singular cochains and an
arbitrary finite closed cover of the underlying scheme. -/
theorem acyclic (A : Type) [AddCommGroup A] (F : Finset ι) (U : ι → Set Z.X)
    (hU : ∀ k ∈ F, IsClosed (U k)) (hcov : ∀ x : Z.X, ∃ k ∈ F, x ∈ U k) :
    AcyclicOn s A F U := by
  classical
  induction F using Finset.induction_on generalizing Z with
  | empty =>
    have he : IsEmpty (Z.pt s) := ⟨fun x => by
      obtain ⟨k, hk, _⟩ := hcov x.val.support
      exact Finset.notMem_empty _ hk⟩
    intro i j e x hx _
    exact ⟨0, Subsingleton.elim _ _, fun k hk => (Finset.notMem_empty _ hk).elim⟩
  | @insert a F ha ih =>
    let V : TopologicalSpace.Closeds Z.X :=
      ⟨⋃ k ∈ F, U k, F.finite_toSet.isClosed_biUnion (fun k hk => hU k (Finset.mem_insert_of_mem hk))⟩
    let W : TopologicalSpace.Closeds Z.X := ⟨U a, hU a (Finset.mem_insert_self ..)⟩
    have cov : (V : Set Z.X) ∪ (W : Set Z.X) = Set.univ := by
      apply Set.eq_univ_of_forall
      intro x
      obtain ⟨k, hk, hx⟩ := hcov x
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact Or.inr hx
      · exact Or.inl (Set.mem_iUnion₂.mpr ⟨k, hk, hx⟩)
    let C := BinaryClosedCover.ofClosed Z V W cov
    have hl : Set.range C.leftIn.hom = V := BinaryClosedCover.ofClosed_left _ _ _ cov
    have hr : Set.range C.rightIn.hom = U a := BinaryClosedCover.ofClosed_right _ _ _ cov
    have hL : ∀ k ∈ F, U k ⊆ Set.range C.leftIn.hom := by
      rw [hl]
      intro k hk x hx
      exact Set.mem_iUnion₂.mpr ⟨k, hk, hx⟩
    have leftCov (x : C.left.X) : ∃ k ∈ F, x ∈ C.leftIn.hom ⁻¹' U k := by
      obtain ⟨k, hk, hx⟩ := Set.mem_iUnion₂.mp (show C.leftIn.hom x ∈ ⋃ k ∈ F, U k
        from hl.le (Set.mem_range_self x))
      exact ⟨k, hk, hx⟩
    have left := ih (Z := C.left) (fun k => C.leftIn.hom ⁻¹' U k)
      (fun k hk => (hU k (Finset.mem_insert_of_mem hk)).preimage C.leftIn.hom.continuous)
      leftCov
    have inter := ih (Z := C.overlap) (fun k => C.toLeft.hom ⁻¹' (C.leftIn.hom ⁻¹' U k))
      (fun k hk => ((hU k (Finset.mem_insert_of_mem hk)).preimage
        C.leftIn.hom.continuous).preimage C.toLeft.hom.continuous)
      (fun x => leftCov (C.toLeft.hom x))
    intro i j e x hx hu
    obtain ⟨y, hy, hyR, hyF⟩ := step s C F U left inter hL e x hx
      (fun k hk => hu k (Finset.mem_insert_of_mem hk)) (by rw [hr]; exact hu a (Finset.mem_insert_self ..))
    refine ⟨y, hy, ?_⟩
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk
    · rwa [← hr]
    · exact hyF k hk

/-- A simultaneous primitive on an actual finite family of closed subschemes. -/
theorem primitive [Finite ι] {Y : ι → SFT S} (f : ∀ k, Y k ⟶ Z)
    [∀ k, IsClosedImmersion (f k).hom] (hcov : ∀ z : Z.X, ∃ k, z ∈ Set.range (f k).hom)
    (e : i + 1 = j) (x : (complex s A Z).E j) (hx : (complex s A Z).Cycle x)
    (hzero : ∀ k, (res s A (f k)).f j x = 0) :
    ∃ y : (complex s A Z).E i, (complex s A Z).d e y = x ∧ ∀ k, (res s A (f k)).f i y = 0 := by
  let := Fintype.ofFinite ι
  have h := acyclic s A Finset.univ (fun k => Set.range (f k).hom)
    (fun k _ => (f k).hom.isClosedEmbedding.isClosed_range)
    (fun z => by simpa using hcov z)
  obtain ⟨y, hy, hv⟩ := h e x hx (fun k _ => (res_zero_iff (f k)).mp (hzero k))
  exact ⟨y, hy, fun k => (res_zero_iff (f k)).mpr (hv k (Finset.mem_univ k))⟩

end StackMHS.Boundary.ClosedCover
