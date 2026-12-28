module

public import StackMHS.Duality.GermRelative
public import StackMHS.Duality.GermSumCup
public import StackMHS.Betti.Singular.ZoneSupport

/-!
# Comparing products of germs with the relative Betti cup product

An ordinary germ on an open embedding extends uniquely as a germ along
its image. A cochain vanishing near the boundary is a relative zone
cochain. Restriction to the open determines a relative zone cochain
already at the level of cochains. This gives a test for compatibility
with the scheme product that only involves ordinary cochains on the open.
-/

@[expose] public noncomputable section

open Function Set Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Betti

namespace StackMHS.Betti.GermSum

variable {D X U : Type} [TopologicalSpace D] [TopologicalSpace X] [TopologicalSpace U]
    {f : C(D,X)} {j : C(U,X)} (p : SupportPair f j)
    {i m n : ℤ}

include p in
theorem restrictAlong_bijective (i : ℤ) : Bijective ((restrictAlong j).f i) := by
  refine ⟨Zone.injective_pullZ_open j _ p.openEmbedding ?_,
    restrictAlong_surjective j p.openEmbedding.injective i⟩
  rintro _ ⟨u,rfl⟩
  exact Or.inl ⟨u,trivial,rfl⟩

abbrev liftOpen : cochains U ⟶ₖ Zone.cx ℚ (Zone.ord (range j)) :=
  (restrictAlong j).inverse (restrictAlong_bijective p)

abbrev liftSupported (f : C(D,X)) :
    (vanishing (range f)).cx ⟶ₖ Zone.cx ℚ (Zone.rel (range f)) :=
  (zoneToVanishing _).inverse (zoneToVanishing_bijective _)

theorem read_liftOpen (x : (cochains U).H i) :
    p.zOrd ((liftOpen p).H i x) = Zone.allEquiv.symm x := by
  change Zone.allEquiv.symm ((restrictAlong j).H i ((liftOpen p).H i x)) = _
  apply congrArg Zone.allEquiv.symm
  change ((restrictAlong j).H i).comp ((liftOpen p).H i) x = x
  have h : (restrictAlong j).comp (liftOpen p) = Cx.Hom.id _ :=
    Cx.Hom.ext fun _ z => (restrictAlong j).f_inverse_apply (restrictAlong_bijective p) z
  rw [← Cx.Hom.comp_H,h,Cx.Hom.id_H]
  rfl

theorem read_liftSupported (x : (vanishing (range f)).cx.H i) :
    p.zRel ((liftSupported f).H i x) =
      (Zone.relEquiv f).symm ((toRelative f).H i x) := by
  let r := Zone.readLift (A := ℚ) (Zone.rel (range f)) f (.id X)
    (fun _ => trivial) (fun z => mem_range_self z)
  change (Zone.relEquiv f).symm (r.H i ((liftSupported f).H i x)) = _
  rw [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H]
  dsimp only [r]
  suffices h : (Zone.readLift (A := ℚ) (Zone.rel (range f)) f (.id X)
      (fun _ => trivial) (fun z => mem_range_self z)).comp (liftSupported f) = toRelative f by
    rw [h]
  refine Cx.Hom.ext fun a z => ?_
  ext
  · rw [Cx.Hom.comp_f, AddMonoidHom.comp_apply,
      Zone.fst_readLift (r := Zone.rel (range f)) f (.id X) (fun _ => trivial) (fun z => mem_range_self z)]
    exact congrArg (vanishing (range f)).val
      ((zoneToVanishing (range f)).f_inverse_apply (zoneToVanishing_bijective _) z)
  · rw [Cx.Hom.comp_f, AddMonoidHom.comp_apply,
      Zone.snd_readLift (r := Zone.rel (range f)) f (.id X) (fun _ => trivial) (fun z => mem_range_self z)]
    rfl

abbrev readOnOpen (f : C(D,X)) (j : C(U,X)) :
    Zone.cx ℚ (Zone.rel (range f)) ⟶ₖ cochains U :=
  Zone.pullZ j (Zone.pre_to_one (r := Zone.rel (range f)) fun _ => trivial)

include p in
theorem readOnOpen_injective (i : ℤ) : Injective ((readOnOpen f j).f i) := by
  apply Zone.injective_pullZ_open _ _ p.openEmbedding
  intro x _
  by_cases h : x ∈ range f
  · exact Or.inr h
  obtain ⟨u,rfl⟩ := p.cover h
  exact Or.inl ⟨u,trivial,rfl⟩

theorem readOnOpen_lift (z : (vanishing (range f)).cx.E i) :
    (readOnOpen f j).f i ((liftSupported f).f i z) =
      (pull j).f i ((vanishing _).val z) := by
  have h : readOnOpen f j = (pull j).comp (Zone.relax (Zone.rel_le_one (range f))) :=
    (Zone.pullZ_relax (Zone.rel_le_one (range f)) j (Zone.preOne j)).symm
  rw [h, Cx.Hom.comp_f, AddMonoidHom.comp_apply, ← zoneToVanishing_val, liftSupported,
    Cx.Hom.f_inverse_apply]

variable {M N : Cx.{0}} (c : Cx.Pairing M N N)
    (a : M ⟶ₖ cochains U) (v : N ⟶ₖ (vanishing (range f)).cx)
    (comm : ∀ {i m n : ℤ} (e : i+m=n) (x : M.E i) (y : N.E m),
      (pull j).f n ((vanishing _).val (v.f n (c.f e x y))) =
        (product U).f e (a.f i x) ((pull j).f m ((vanishing _).val (v.f m y))))

include comm in
theorem maps_zones :
    c.Maps (Zone.cupZ ℚ p.zone_cov) ((liftOpen p).comp a)
      ((liftSupported f).comp v) ((liftSupported f).comp v) := by
  intro i m n e x y
  apply readOnOpen_injective p n
  have h := Zone.cupZ_pull (R := ℚ) p.zone_cov (Zone.one_mul_le 1) j
    (Zone.pre_to_one (r := Zone.ord (range j)) fun u => mem_range_self u)
    (Zone.pre_to_one (r := Zone.rel (range f)) fun _ => trivial)
    (Zone.pre_to_one (r := Zone.rel (range f)) fun _ => trivial) e
    ((liftOpen p).f i (a.f i x)) ((liftSupported f).f m (v.f m y))
  refine Eq.trans ?_ h.symm
  change (readOnOpen f j).f n ((liftSupported f).f n (v.f n (c.f e x y))) =
    (product U).f e ((restrictAlong j).f i ((liftOpen p).f i (a.f i x)))
      ((readOnOpen f j).f m ((liftSupported f).f m (v.f m y)))
  rw [readOnOpen_lift, readOnOpen_lift, liftOpen, Cx.Hom.f_inverse_apply, comm]

include comm p in
theorem supportCup_germs (e : i+m=n) (x : M.H i) (y : N.H m) :
    supportCup f j e (Zone.allEquiv.symm (a.H i x))
        ((Zone.relEquiv f).symm ((toRelative f).H m (v.H m y))) =
      (Zone.relEquiv f).symm ((toRelative f).H n (v.H n (c.H e x y))) := by
  rw [← read_liftOpen p, ← read_liftSupported p, ← read_liftSupported p,
    p.supportCup_zone]
  have h := (maps_zones p c a v comm).H e x y
  simp only [Cx.Hom.comp_H, AddMonoidHom.comp_apply] at h
  exact congrArg p.zRel h.symm

end StackMHS.Betti.GermSum
