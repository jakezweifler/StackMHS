/-
Adapted from OpenAI, openai/math, Apache License 2.0.
Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
Source lean/OAI/NumberTheory/Transcendence/Geo/Deligne/MixedLog.lean.
StackMHS port to Lean 4.36.0. Updated sibling imports.
Scope the concrete-instance linter to allow conditional proof steps.
Split the kernel conversions in outcome_hyper and co_rg into comparisons before and after
reindexing. The public outcome uses the original raw proof and has unchanged hypotheses.
-/
module

public import StackMHS.Geometry.Kahler.LogPurity
public import StackMHS.Hodge.Deligne.MixedLeray
public import StackMHS.Hodge.Deligne.Weight
public import StackMHS.Geometry.Log.Constants
import StackMHS.Geometry.Analytic.Dolbeault
import StackMHS.Betti.An.Smooth

/-!
# Mixed Hodge theory from logarithmic purity

Set up the comparison to smooth forms for the whole diagram
of good pairs. For any integrator we obtain strictness for F and
weights and a criterion for opposition via the unfiltered comparison.
-/

-- Conditional interfaces receive their instances in separate assembly proofs.
set_option linter.concreteInstances false

@[expose] public section
noncomputable section

open CategoryTheory Function

namespace OAI.NumberTheory.Transcendence.Geo.MixedLog

open Analytic Deligne DiffSpace SnPair

attribute [local implicit_reducible] openF barF

variable {K : Type} [Field K] (s : K →+* ℂ)

abbrev T := (anSites s).pre (barF _)
abbrev S := (anSites s).pre (openF _)
abbrev B : Coeffs (S s) := (S s).constants ℂ
abbrev j : (S s).Map (T s) := (anSites s).preMap (snOpen _)

@[implicit_reducible] def L : Coeffs (T s) :=
  deRham.coeffs (logHolSpaces s)

def w : (L s).WFil := weightCoeffs _

open AlgebraicGeometry
abbrev onOpen := openF _ ⋙ SFT.anPlotFunctor (Sp.pt s)

@[implicit_reducible] def H : Coeffs (S s) :=
  deRham.coeffs (SnPair.openF _ ⋙ holSpaces s)

@[implicit_reducible] def R : Coeffs (S s) :=
  (PlotCat.smoothCoeffs .hol).pre (onOpen s)

def log : (L s).Arrow (H s) :=
  deRham.nat (spacesOpenHol s)

def u : (H s).Hom (R s) :=
  PlotCat.holToSmooth.cxHom.pre (onOpen s)

def a : (L s).Arrow (R s) :=
  (u s).arrow.comp (log s)

def co : (B s).Hom (H s) :=
  PlotCat.holConst.single.pre (onOpen s)

def b : (B s).Hom (R s) :=
  (PlotCat.smoothConst _).single.pre (onOpen s)

def σ : (R s).Hom (R s) :=
  (PlotCat.smoothBar _).cxHom.pre (onOpen s)

def c : (B s).Hom (B s) :=
  Coeffs.Hom.const _ (Cx.single.map 0 (starRingEnd ℂ).toAddMonoidHom)

lemma log_base : (log s).base = j s := rfl

lemma a_base : (a s).base = j s :=
  (Sites.Map.comp_id (log s).base).trans (log_base s)

lemma invol : (σ s).comp (σ s) = Coeffs.Hom.id _ :=
  congrArg (fun t => (CDGACoeffs.Map.cxHom t).pre (onOpen s)) (PlotCat.smoothBar_twice _)

lemma comm : (σ s).comp (b s) = (b s).comp (c s) := by
  apply Coeffs.Hom.arrow_injective
  rw [Coeffs.Hom.comp_arrow,Coeffs.Hom.comp_arrow]
  exact congrArg (fun t => Coeffs.Arrow.pre t (onOpen s)) (PlotCat.smoothBar_const _).single

lemma u_co : (u s).comp (co s) = b s := by
  have e : PlotCat.holToSmooth.cxHom.comp PlotCat.holConst.single =
      (PlotCat.smoothConst _).single := by
    apply Coeffs.Hom.arrow_injective
    rw [Coeffs.Hom.comp_arrow]
    refine PlotCat.holToSmooth_const.single.trans ?_
    change Coeffs.Arrow.comp _ (Coeffs.Arrow.const (Sites.Map.id _)
      (Cx.single.map 0 (AddMonoidHom.id ℂ))) = _
    rw [Cx.single.map_id, Coeffs.Arrow.const_id, Coeffs.Arrow.comp_id]
  exact congrArg (fun t => Coeffs.Hom.pre t (onOpen s)) e

attribute [local irreducible]
  CxSh.god CxSh.sectionCx CxSh.Arrow.rg CxSh.Hom.rg Geom.pushCx

lemma u_qiso : (u s).rg.Qiso :=
  fun Y => (Form.shOfHol_qiso (Y.unop.U.pt (Sp.pt s))).rg

lemma pure [LogPurity] : Coeffs.Log.PureOpen (w s) (j s) (a s) (σ s) (b s) (c s) where
  nonneg Y := Form.sh_isGE (Y.U.pt (Sp.pt s))
  nonnegB _ _ := Cx.single.isGE
  invol := invol s
  base := a_base s
  comm := comm s
  qiso Y := Form.shConst_qiso (Y.U.pt (Sp.pt s))
  opposed Y := LogPurity.opposed Y (Sp.pt s)

/-- Package the consequences. -/
structure Outcome {J : Type*} [Category* J] (I : Integrator J)
    {L H B : J ⥤ Cx} {F : ℤ → J ⥤ Cx}
    (log : Cx.NatX L H) (inc : ∀ p, Cx.NatX (F p) L)
    (co : Cx.NatX B H) (c : Cx.NatX B B) (t : FilTest B) : Prop where
  inj_F (p n) : Injective (I.hmap (inc p) n)
  inj_W (w n) : Injective (I.hmap (t.inc w) n)
  identify {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℤ}
    (e : V ≃+ I.H n B) (κ : V → V)
    {W P Q : ℤ → Submodule ℂ V}
    (hw : ∀ w x, x ∈ W w ↔ ∃ y, I.hmap (t.inc w) n y = I.hmap t.via n (e x))
    (hp : ∀ p x z, I.hmap log n z = I.hmap co n (e x) →
      (x ∈ P p ↔ ∃ y, I.hmap (inc p) n y = z))
    (hk : ∀ x, I.hmap c n (e x) = e (κ x))
    (hq : ∀ p x, x ∈ Q p ↔ κ x ∈ P p) :
    Groups.IsOpposed W P Q

-- Compare filtered coefficient systems before taking derived sections. Keeping
-- the subtheory abstract here avoids reducing the full Godement construction.
private theorem outcome_inc {J : Type*} [Category* J] {Z : Sites J}
    {A : Coeffs Z} {I : Integrator Jᵒᵖ} {B H : Jᵒᵖ ⥤ Cx}
    (log : Cx.NatX A.Rsections H) (co : Cx.NatX B H) (c : Cx.NatX B B) (t : FilTest B)
    (i i' : ℤ → Σ F : Coeffs Z, F.Hom A) (e : i = i')
    (h : Outcome I log (fun p => (i p).2.rg) co c t) :
    Outcome I log (fun p => (i' p).2.rg) co c t := by
  subst i'
  exact h

private theorem outcome_congr {J : Type*} [Category* J] {I : Integrator J}
    {L H L' H' B : J ⥤ Cx} {F F' : ℤ → J ⥤ Cx}
    {f : Cx.NatX L H} {f' : Cx.NatX L' H'}
    {u : ∀ p, Cx.NatX (F p) L} {u' : ∀ p, Cx.NatX (F' p) L'}
    {v : Cx.NatX B H} {v' : Cx.NatX B H'} {c : Cx.NatX B B} {t : FilTest B}
    (eL : L = L') (eH : H = H') (eF : ∀ p, F p = F' p)
    (ef : HEq f f') (eu : ∀ p, HEq (u p) (u' p)) (ev : HEq v v')
    (h : Outcome I f u v c t) :
    Outcome I f' u' v' c t := by
  subst L' H'
  have e := funext eF
  subst F'
  have hu : u = u' := funext fun p => eq_of_heq (eu p)
  rw [← eq_of_heq ef, ← hu, ← eq_of_heq ev]
  exact h

section
variable {A J : Type*} [Category* A] [Category* J]
    (S : DiffSpace.SheafTheory) {X : A ⥤ DiffSpace} {Y Z : J ⥤ DiffSpace} {G : J ⥤ A}

private theorem nat_heq (η : Z ⟶ Y) :
    HEq (S.nat η).rg (S.hyper.nat η) := by rfl

private theorem eval_heq {T : DiffSpace.SheafTheory} (u : T.Hom S) (Y : J ⥤ DiffSpace) :
    HEq (u.hom.pre Y).rg (u.hyper.eval Y) := by rfl

private theorem nat_reindex (P : DiffSpace.Theory) (η : G ⋙ X ⟶ Y) :
    HEq (P.nat η) (show Cx.NatX (P.eval Y) (G.op ⋙ P.eval X) from P.nat η) := by rfl

private theorem outcome_hyper (S : DiffSpace.SheafTheory)
    (η : G ⋙ X ⟶ Y) {I : Integrator Jᵒᵖ} {B : Jᵒᵖ ⥤ Cx}
    (co : Cx.NatX B (S.coeffs (G ⋙ X)).Rsections)
    (co' : Cx.NatX B (G.op ⋙ S.hyper.eval X)) (e : HEq co co')
    (c : Cx.NatX B B) (t : FilTest B)
    (h : Outcome I (S.nat η).rg (fun p => ((S.coeffs Y).cut p).ι.rg) co c t) :
    Outcome I
      (show Cx.NatX (S.hyper.eval Y) (G.op ⋙ S.hyper.eval X) from S.hyper.nat η)
      (fun p => (S.cut p).ι.hyper.eval Y) co' c t := by
  have h' := outcome_inc (A := S.coeffs Y) (S.nat η).rg co c t
      (fun p => ⟨_, ((S.coeffs Y).cut p).ι⟩)
      (fun p => ⟨_, (S.cut p).ι.hom.pre Y⟩) rfl h
  exact outcome_congr (S.hyper_eval Y).symm
    ((S.hyper_eval (G ⋙ X)).symm.trans (S.hyper.eval_reindex X G))
    (fun p => ((S.cut p).sh.hyper_eval Y).symm)
    ((nat_heq S η).trans (nat_reindex S.hyper (G := G) (X := X) η))
    (fun p => eval_heq S (S.cut p).ι Y) e h'

end

-- Compare the two presentations of the unit on plot spaces first. Reindex the
-- equality afterwards so the kernel never expands the Godement resolution on SNC.
private lemma whisker_heq {A D : Type*} [Category* A] [Category* D]
    {P Q P' Q' : A ⥤ Cx} {α : Cx.NatX P Q} {β : Cx.NatX P' Q'}
    (hP : P = P') (hQ : Q = Q') (e : HEq α β) (F : D ⥤ A) :
    HEq (α.whisker F) (β.whisker F) := by
  subst P' Q'
  rw [eq_of_heq e]

private lemma rg_pre_heq {A D : Type*} [Category* A] [Category* D]
    {Z : Sites A} {P Q : Coeffs Z} (α : P.Hom Q) (F : D ⥤ A) :
    HEq (α.pre F).rg (α.rg.whisker F.op) := by rfl

private lemma hol_heq : HEq PlotCat.holConst.single.rg PlotCat.holAugment := by rfl

private lemma hol_open_heq :
    HEq (PlotCat.holAugment.whisker (onOpen s).op) (restrictMap (toHol s)) := by rfl

private lemma co_rg : HEq (co s).rg (restrictMap (toHol s)) := by
  exact (rg_pre_heq PlotCat.holConst.single (onOpen s)).trans
    ((whisker_heq rfl PlotCat.holDR_eq.symm hol_heq (onOpen s).op).trans (hol_open_heq s))

variable [LogPurity] (I : Integrator (SNC K)ᵒᵖ)

section

attribute [local irreducible] L H R log u b co σ c

private theorem raw :
    Outcome I (log s).rg (fun p => ((L s).cut p).ι.rg)
      (co s).rg (c s).rg ((j s).weightTest (B s)) where
  inj_F := (pure s).injective_cut I
  inj_W := (pure s).injective_weight I
  identify {_} _ _ {n} e κ {_ _ _} hw hp hk hq := by
    refine (pure s).identify I e κ hw ?_ hk hq
    intro p x z g
    refine hp p x z ?_
    have hi : Injective (I.hmap (u s).rg n) := (I.qiso (u_qiso s) n).1
    rw [a, Coeffs.Arrow.rg_comp, Coeffs.Hom.rg_arrow, ← u_co,
      Coeffs.Hom.rg_comp, I.hmap_comp, I.hmap_comp] at g
    exact hi g

end

def conjugate : Cx.NatX ((anSites s).constants ℂ).Rsections
    ((anSites s).constants ℂ).Rsections :=
  (Coeffs.Hom.const (anSites s) (Cx.single.map 0 (starRingEnd ℂ).toAddMonoidHom)).rg

omit [LogPurity] in
private lemma c_rg : (c s).rg = restrictMap (conjugate s) := rfl

omit [LogPurity] in
private lemma weight_test :
    (j s).weightTest (B s) = snTest ((anSites s).constants ℂ) := rfl

theorem outcome :
    Outcome I (LogHolOpen s) (LogHolinc s)
      (restrictMap (toHol s)) (restrictMap (conjugate s)) (snTest ((anSites s).constants ℂ)) := by
  rw [← c_rg, ← weight_test]
  exact outcome_hyper deRham (G := SnPair.openF (Sp K)) (X := holSpaces s)
    (Y := logHolSpaces s) (spacesOpenHol s) (co s).rg (restrictMap (toHol s))
    (co_rg s) (c s).rg ((j s).weightTest (B s)) (raw s I)

end OAI.NumberTheory.Transcendence.Geo.MixedLog
