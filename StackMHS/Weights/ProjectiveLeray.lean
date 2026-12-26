module

public import StackMHS.Hodge.Deligne.WeightBounds
public import StackMHS.Geometry.TopSite.Local
public import StackMHS.Geometry.Topos.CxShConst
import StackMHS.Geometry.Topos.SkySplit
import StackMHS.Geometry.Topos.GodAug

/-!
# The first Leray step for connected punctured neighborhoods

If a continuous map j has a neighborhood basis with nonempty connected
preimages, the ordinary unit on any constant sheaf is an isomorphism.
In degree zero ordinary and derived pushforward of a nonnegative complex
agree. Thus the zeroth truncation of the derived pushforward of a constant
group in degree zero comes from the original constant sheaf on the base.
The Leray criterion for Wᵢ on Hⁱ then says exactly that a class comes
by restriction from the base.
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace OAI.NumberTheory.Transcendence

namespace StackMHS.Weights.Leray

section Ordinary

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (j : C(Y, X)) (C : Cx.{0})

/-- The constant section over the inverse image of an open. -/
private def constOver (U : Opens X) (i : ℤ) (x : C.E i) :
    ((TopSite.map j).over U).Hom (Sheets.const (TopSite Y) (C.E i)) where
  app _ _ := x
  map {V} {_} _ := Sheets.global_const (TopSite Y) x V

private theorem adjoint_const {U : Opens X} {p : X} (hp : p ∈ U)
    (i : ℤ) (x : C.E i) :
    (((TopSite.map j).adjoint (CxSh.Arrow.const (TopSite.map j) (.id C)) rfl).app p).f i x =
      (TopSite.map j).pushGerm (U := U) (q := p) ⟨hp⟩ (constOver j C U i x) := by
  let f := TopSite.map j
  let u := CxSh.Arrow.const f (.id C)
  let a := f.adjoint u rfl
  let t : (f.pushSheets (Sheets.const (TopSite Y) (C.E i))).Sec U :=
    Sheets.mkSec _ _ (a.map i (Sheets.global_const (TopSite X) x U))
  have h : f.fromPushSec t = constOver j C U i x := by
    apply Sheets.Hom.ext
    funext y hy
    exact congrArg (fun k : (CxSh.const (TopSite X) C).Arrow (CxSh.const (TopSite Y) C) =>
      (k.app y).f i x) (f.counit_adjoint u rfl)
  exact (f.pushGerm_fromPushSec (q := p) ⟨hp⟩ t).symm.trans
    (congrArg (f.pushGerm (U := U) (q := p) ⟨hp⟩) h)

variable (hj : ∀ (x : X) (U : Opens X), x ∈ U →
    ∃ V : Opens X, x ∈ V ∧ V ≤ U ∧ IsConnected (j ⁻¹' V))

include hj

/-- Each stalk of the ordinary direct image of a constant complex is
identified with the same complex by the adjunction map. -/
theorem adjoint_bijective (p : X) (i : ℤ) :
    Function.Bijective
      ((((TopSite.map j).adjoint (CxSh.Arrow.const (TopSite.map j) (.id C)) rfl).app p).f i) := by
  let f := TopSite.map j
  constructor
  · intro x y e
    rw [adjoint_const j C (U := ⊤) (p := p) trivial,
      adjoint_const j C (U := ⊤) (p := p) trivial] at e
    obtain ⟨U,q,g,_,h⟩ := (f.pushGerm_eq _ _ _).mp e
    obtain ⟨V,hv,l,hc⟩ := hj p U q.down
    obtain ⟨z,hz⟩ := hc.nonempty
    exact congrArg (fun k => k.app z ⟨l hz⟩) h
  · intro x
    obtain ⟨U,hp,t,rfl⟩ := f.pushGerm_surj (a := Sheets.const (TopSite Y) (C.E i)) x
    obtain ⟨V,hv,l,hc⟩ := hj p U hp.down
    let r := t.comp (f.overHom (homOfLE l))
    have hc' : ConnectedSpace (Opens.comap j V) := isConnected_iff_connectedSpace.mp hc
    have hl : IsLocallyConstant (fun z : Opens.comap j V => r z ⟨z.property⟩) :=
      Sheets.good_const_iff.mp (r.map (U := Opens.comap j V) (s := fun _ h => h) trivial)
    obtain ⟨z,hz⟩ := hc.nonempty
    refine ⟨r z ⟨hz⟩, ?_⟩
    rw [adjoint_const j C (U := U) (p := p) hp.down]
    apply (f.pushGerm_eq _ _ _).mpr
    refine ⟨V,⟨hv⟩,homOfLE l,rfl,Sheets.Hom.ext ?_⟩
    funext y hy
    exact hl.apply_eq_of_preconnectedSpace ⟨z,hz⟩ ⟨y,hy.down⟩

theorem adjoint_qiso :
    ((TopSite.map j).adjoint (CxSh.Arrow.const (TopSite.map j) (.id C)) rfl).Qiso :=
  fun p => Cx.Hom.qiso_of_bijective _ (adjoint_bijective j C hj p)

end Ordinary

section Derived

attribute [local irreducible] Geom.leray CxSh.sectionCx CxSh.god CxSh.Arrow.rg CxSh.Hom.rg

variable {S T : Site} (f : Geom S T) {A : CxSh S} {B : CxSh T}
    (u : B.Arrow A) (h : u.base = f)

/-- The ordinary direct image calculates the first nontrivial degree
of the derived direct image. -/
theorem pushToR_qisoLE {n : ℤ} (hA : A.IsGE n) : (f.pushToR A).QisoLE n :=
  A.augment.qisoLE_push f fun U => A.intoCochains_qisoLE hA (f.overSh U)

/-- A degree-zero ordinary direct-image comparison gives an isomorphism
with the zeroth truncation of the derived direct image. -/
theorem truncation_qiso (hA : A.IsGE 0) (hB : B.IsLE 0)
    (ha : (f.adjoint u h).Qiso) :
    (CxSh.truncLE.lift (f.Radjoint u h) hB).Qiso := by
  have hl : (CxSh.truncLE.lift (f.Radjoint u h) hB).QisoLE 0 :=
    CxSh.truncLE.qisoLE.cancel_left
      (show (f.Radjoint u h).QisoLE 0 from
        (pushToR_qisoLE f hA).comp (ha.qisoLE 0))
  intro p i
  by_cases hi : i ≤ 0
  · exact hl p i hi
  · exact Cx.bijective_of_subsingletons _ (hB.H p i (by omega))
      (CxSh.truncLE.isLE.H p i (by omega))

/-- Leray weight i on Hⁱ is exactly the image on derived global sections. -/
theorem lerayWeight_iff_range (hA : A.IsGE 0) (hB : B.IsLE 0)
    (ha : (f.adjoint u h).Qiso) (i : ℤ) (x : A.Rsections.H i) :
    f.LerayWeight A i i x ↔ x ∈ Set.range (u.rg.H i) := by
  let l := CxSh.truncLE.lift (f.Radjoint u h) hB
  let a := ((f.Rpush A).truncLE 0).ι
  have e : a.comp l = f.Radjoint u h := rfl
  have he (y) : (a.rg.H i) (l.rg.H i y) = (f.leray A).H i (u.rg.H i y) := by
    rw [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, ← CxSh.Hom.rg_comp, e]
    exact (f.leray_Radjoint_H ⟨0,hA⟩ u h i y).symm
  rw [Geom.LerayWeight, sub_self]
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨y,rfl⟩ := ((truncation_qiso f u h hA hB ha).rg i).surjective z
    exact ⟨y,(f.leray_qiso ⟨0,hA⟩ i).injective ((he y).symm.trans hz)⟩
  · rintro ⟨y,rfl⟩
    exact ⟨l.rg.H i y,he y⟩

end Derived

end StackMHS.Weights.Leray
