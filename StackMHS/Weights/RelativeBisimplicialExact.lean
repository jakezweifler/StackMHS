module

public import StackMHS.Weights.BisimplicialPiece

/-!
# Successive quotients of a relative cone

Fix a target cell X. An inclusion of sources A → B with quotient R
induces an inclusion on the cones with quotient R shifted by one.
The connecting maps between the resulting quotients carry one minus
sign from the cone differential.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Cell

namespace StackMHS.Weights.RelativeBisimplicial

variable {C : Type*} [Category* C] {A B R X : Cell C}
  (P : Cᵒᵖ ⥤ Cx) {u : A ⟶ B} {v : B ⟶ R}
  (s : Cx.ShortExact (pull P v) (pull P u))

section Shift

include s in
theorem shiftedExact :
    Cx.ShortExact (pull P (shiftMap v 1)) (pull P (shiftMap u 1)) := by
  constructor
  · intro n a b h
    apply (R.eShift P (show 1 + (n - 1) = n by omega)).injective
    apply s.inj
    exact congrArg (B.eShift P (show 1 + (n - 1) = n by omega)) h
  · intro n b
    let e : 1 + (n - 1) = n := by omega
    constructor
    · intro h
      have h' : (pull P u).f (n - 1) (B.eShift P e b) = 0 :=
        congrArg (A.eShift P e) h
      obtain ⟨a, ha⟩ := (s.exact _ _).mp h'
      exact ⟨(R.eShift P e).symm a, congrArg (B.eShift P e).symm ha⟩
    · rintro ⟨a, rfl⟩
      exact congrArg (A.eShift P e).symm (s.zero (R.eShift P e a))
  · intro n a
    let e : 1 + (n - 1) = n := by omega
    obtain ⟨b, hb⟩ := s.surj _ (A.eShift P e a)
    exact ⟨(B.eShift P e).symm b, congrArg (A.eShift P e).symm hb⟩

theorem shifted_delta {i j i' j' : ℤ} (e : i + 1 = j) (hi : 1 + i' = i)
    (hj : 1 + j' = j) (a : ((A.shift 1).coh P).H i) :
    R.HShift P hj ((shiftedExact P s).δ e a) =
      -s.δ (show i' + 1 = j' by omega) (A.HShift P hi a) := by
  rw [HShift_apply, HShift_apply,
    ← (shiftedExact P s).naturality (s.shift (-1)) (R.cohShiftIso P 1).hom
      (B.cohShiftIso P 1).hom (A.cohShiftIso P 1).hom
      (cohShiftIso_naturality P 1 v).symm (cohShiftIso_naturality P 1 u).symm,
    s.HEquiv_δ e (show i + -1 = i' by omega) (show j + -1 = j' by omega)]
  simp

end Shift

section Cone

variable (a : A ⟶ X) (b : B ⟶ X) (w : u ≫ b = a ≫ 𝟙 X)

abbrev coneProjection (v : B ⟶ R) := πCone b ≫ shiftMap v 1

theorem coneMap_projection (hv : u ≫ v = 0) :
    coneMap a b u (𝟙 X) w ≫ coneProjection b v = 0 := by
  rw [coneProjection, coneMap_πCone_assoc, ← shiftMap_comp, hv, shiftMap_zero, comp_zero]

theorem square_π :
    pull P (πCone b) ≫ pull P (coneMap a b u (𝟙 X) w) =
      pull P (shiftMap u 1) ≫ pull P (πCone a) := by
  rw [← pull_comp, coneMap_πCone, pull_comp]

theorem square_in :
    pull P (coneMap a b u (𝟙 X) w) ≫ pull P (inCone a) = pull P (inCone b) := by
  rw [← pull_comp, inCone_coneMap, Category.id_comp]

include s in
/-- With the target kept fixed, exactness for the source steps gives
exactness for the cone steps, including the initial empty source. -/
theorem coneMap_exact : Cx.ShortExact (pull P (coneProjection b v))
    (pull P (coneMap a b u (𝟙 X) w)) := by
  have h := shiftedExact P s
  have h₁ := coneShortExact P a
  have h₂ := coneShortExact P b
  have he (i : ℤ) (y : ((B.shift 1).coh P).E i) :
      (pull P (coneMap a b u (𝟙 X) w)).f i ((pull P (πCone b)).f i y) =
        (pull P (πCone a)).f i ((pull P (shiftMap u 1)).f i y) :=
    Cx.square_f_apply (square_π P a b w) y
  have hf (i : ℤ) (z : ((cone b).coh P).E i) :
      (pull P (inCone a)).f i ((pull P (coneMap a b u (𝟙 X) w)).f i z) =
        (pull P (inCone b)).f i z :=
    congrArg (fun f => f.f i z) (square_in P a b w)
  rw [coneProjection, pull_comp]
  constructor
  · intro i
    exact (h₂.inj i).comp (h.inj i)
  · intro i z
    constructor
    · intro hz
      obtain ⟨y, rfl⟩ := (h₂.exact i z).mp (by rw [← hf, hz, map_zero])
      rw [he] at hz
      obtain ⟨t, rfl⟩ := (h.exact i y).mp (h₁.inj _ (by rw [hz, map_zero]))
      exact ⟨t, rfl⟩
    · rintro ⟨t, rfl⟩
      rw [Cx.comp_f, AddMonoidHom.comp_apply, he, h.zero, map_zero]
  · intro i z
    obtain ⟨y, hy⟩ := h₂.surj _ ((pull P (inCone a)).f i z)
    obtain ⟨x, hx⟩ := (h₁.exact i (z - (pull P (coneMap a b u (𝟙 X) w)).f i y)).mp
      (by rw [map_sub, hf, hy, sub_self])
    obtain ⟨t, rfl⟩ := h.surj _ x
    exact ⟨(pull P (πCone b)).f i t + y, by rw [map_add, he, hx, sub_add_cancel]⟩

/-- The connecting map on cones is induced by the shifted source sequence. -/
theorem coneMap_delta {i j i' j' : ℤ} (e : i + 1 = j) (hi : 1 + i' = i)
    (hj : 1 + j' = j) (x : ((A.shift 1).coh P).H i) :
    R.HShift P hj ((coneMap_exact P s a b w).δ e ((pull P (πCone a)).H i x)) =
      -s.δ (show i' + 1 = j' by omega) (A.HShift P hi x) := by
  rw [(shiftedExact P s).naturality (coneMap_exact P s a b w)
    (𝟙 ((R.shift 1).coh P)) (pull P (πCone b)) (pull P (πCone a))
    (show 𝟙 _ ≫ pull P (coneProjection b v) =
      pull P (shiftMap v 1) ≫ pull P (πCone b) by rw [Category.id_comp, coneProjection, pull_comp])
    (square_π P a b w), Cx.id_H, AddMonoidHom.id_apply]
  exact shifted_delta P s e hi hj x

end Cone

section Ambient

variable (a : A ⟶ X) (b : B ⟶ X) (w : u ≫ b = a ≫ 𝟙 X)

/-- The first cone has no source terms. -/
def initialIso [IsEmpty A.ι] : cone a ≅ X where
  hom := coneDesc a (𝟙 _) (Cell.Hom.ext fun i _ => isEmptyElim i)
  inv := inCone a
  hom_inv_id := by
    apply Cell.Hom.ext
    rintro (i | i) j
    · exact isEmptyElim i
    cases j with
    | inl j => exact isEmptyElim j
    | inr j => simp [Cell.comp_f]
  inv_hom_id := inCone_desc ..

theorem initial_exact [IsEmpty A.ι] :
    Cx.ShortExact (pull P (initialIso a).hom)
      (pull P (0 : Cell.empty C ⟶ cone a)) := by
  have h := Cx.iso_bijective (pullIso P (initialIso a))
  constructor
  · exact fun i => (h i).1
  · intro i y
    exact iff_of_true (Subsingleton.elim _ _) ((h i).2 y)
  · intro i y
    exact ⟨0, Subsingleton.elim _ _⟩

/-- The differential out of the ambient column has positive sign. -/
theorem initial_delta [IsEmpty A.ι] {i j : ℤ} (e : i + 1 = j) (x : (X.coh P).H i) :
    (pull P v).H i
      (R.HShift P (show 1 + i = j by omega)
        ((coneMap_exact P s a b w).δ e ((pull P (initialIso a).hom).H i x))) =
      (pull P b).H i x := by
  have h := (coneMap_exact P s a b w).naturality (coneShortExact P b)
    (pull P (shiftMap v 1)) (𝟙 ((cone b).coh P)) (pull P (inCone a))
    (show pull P (shiftMap v 1) ≫ pull P (πCone b) =
      𝟙 _ ≫ pull P (coneProjection b v) by rw [Category.id_comp, coneProjection, pull_comp])
    (show 𝟙 _ ≫ pull P (inCone b) = pull P (coneMap a b u (𝟙 X) w) ≫
       pull P (inCone a) by rw [square_in, Category.id_comp])
    e ((pull P (initialIso a).hom).H i x)
  have h' : (pull P (inCone a)).H i ((pull P (initialIso a).hom).H i x) = x :=
    Cx.iso_hom_inv_H_apply (pullIso P (initialIso a)) x
  rw [h'] at h
  rw [← HShift_naturality, ← h, coneShortExact_δ]

end Ambient

end StackMHS.Weights.RelativeBisimplicial
