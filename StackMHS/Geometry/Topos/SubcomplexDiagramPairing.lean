/-
Adapted from OpenAI, openai/math, Apache License 2.0.
Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
Source lean/OAI/NumberTheory/Transcendence/Geo/Topos/SubcomplexDiagramPairing.lean.
StackMHS port to Lean 4.36.0. Updated sibling imports.
-/
module

public import StackMHS.Geometry.Topos.SubcomplexDiagram
public import StackMHS.Geometry.Topos.SubcomplexPairing
public import StackMHS.Geometry.Topos.DiagramPairing

/-!
# Restricting a pairing of coefficient systems
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Coeffs
open CategoryTheory

variable {J : Type*} [Category* J]

variable {S : Sites J} {T : Sites J}
variable {X : Coeffs S} {Y : Coeffs S} {Z : Coeffs S}
variable {U : Coeffs T} {V : Coeffs T} {W : Coeffs T}
variable {K : Type*} [Ring K]
variable (p : Pairing X Y Z) {i j k : ℤ}

namespace Pairing

def MapsTo (A : X.Subcomplex) (B : Y.Subcomplex) (C : Z.Subcomplex) : Prop :=
  ∀ s, (p.app s).MapsTo (A s) (B s) (C s)

variable {A : X.Subcomplex} {B : Y.Subcomplex} {C : Z.Subcomplex}

def restrict (h : p.MapsTo A B C) : Pairing A.cx B.cx C.cx where
  app s := (p.app s).restrict (h s)
  naturality f := (p.naturality f).restrict (h _) (h _) (A.mapsTo f) (B.mapsTo f) (C.mapsTo f)

lemma maps_restrict (h : p.MapsTo A B C) :
    (p.restrict h).Maps p A.ι B.ι C.ι :=
  fun s => (p.app s).maps_restrict (h s)


variable {p}

lemma MapsArrow.restrict
    {D : U.Subcomplex} {E : V.Subcomplex} {F : W.Subcomplex} {q : Pairing U V W}
    {a b c} (m : p.MapsArrow q a b c)
    (hp : p.MapsTo A B C) (hq : q.MapsTo D E F) (ha hb hc) :
    (p.restrict hp).MapsArrow (q.restrict hq) (a.restrict ha) (b.restrict hb) (c.restrict hc) :=
  fun s => (m s).restrict (hp s) (hq s) (ha s) (hb s) (hc s)

lemma Maps.restrict {U : Coeffs S} {V : Coeffs S} {W : Coeffs S}
    {D : U.Subcomplex} {E : V.Subcomplex} {F : W.Subcomplex} {q : Pairing U V W}
    {a b c} (m : p.Maps q a b c)
    (hp : p.MapsTo A B C) (hq : q.MapsTo D E F) (ha hb hc) :
    (p.restrict hp).Maps (q.restrict hq) (a.restrict ha) (b.restrict hb) (c.restrict hc) :=
  fun s => (m s).restrict (hp s) (hq s) (ha s) (hb s) (hc s)

lemma Bilinear.restrict [X.Scalar K] [Y.Scalar K] [Z.Scalar K]
    [A.Stable K] [B.Stable K] [C.Stable K]
    (m : p.Bilinear K) (hp : p.MapsTo A B C) :
    (p.restrict hp).Bilinear K :=
  fun s => (m s).restrict (hp s)

end Pairing

lemma truncLE.pairing (h : i+j ≤ k) :
    p.MapsTo (X.truncLE i) (Y.truncLE j) (Z.truncLE k) :=
  fun s => CxSh.truncLE.pairing (p.app s) h

lemma cut.pairing (h : k ≤ i+j) :
    p.MapsTo (X.cut i) (Y.cut j) (Z.cut k) :=
  fun s => CxSh.cut.pairing (p.app s) h

end OAI.NumberTheory.Transcendence.Coeffs
