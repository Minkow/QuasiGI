import Supplement.CentralCoordinates.Read
import Supplement.CentralCoordinates.Degree

/-!
# Using every pair except the anchor

The anchor can be chosen arbitrarily. The remaining indices carry
independent linear and quadratic changes. Neither the pivot nor
the indexing set requires a preferred ordering.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.CentralCoordinates
open Subgroup Multiplicative QuadraticLabels
universe u v w
variable {G F : Type v} [Group G] [Field F] {I : Type u}

namespace Array
variable {D : Array I F G} [CharP F 2] (m : D.Moves) (b : D.Abelian)

def Moves.strings (k : I) (p : {i // i ≠ k}) :
    (D.block b).Strings {i // i ≠ k} F where
  L := centerLine b
  Y := positive b k
  pivot := p
  U i := positive b i.val
  X i := negative b i.val
  scale a := by
    obtain ⟨g,s,t⟩ := m.scale a
    exact ⟨g,fun _ h => subset_closure (s _ h),t⟩
  readU := m.readY b p.property.symm
  readX := m.readX b p.property.symm
  mix i a := by
    obtain ⟨g,t⟩ := m.transfer i.val k i.property a
    exact ⟨g,⟨t.preserves b,t.z,t.otherY _ i.property.symm,
      fun j => t.otherX _ j.property,
      fun j n => t.otherY _ (fun e => n (Subtype.ext e))⟩,t.y⟩
  bend i t := by
    obtain ⟨g,h⟩ := m.twist i.val t
    exact ⟨g,⟨h.preserves b,h.z,h.y k,fun j => h.y j.val,
      fun j n => h.otherX _ (fun e => n (Subtype.ext e))⟩,h.x⟩

variable [Finite G] [Finite F] {J : Type w} [Finite J] (P : Fusion.Directions J F G)
include m b

theorem Moves.certificate (h : P.Independent) (n : 8 ≤ Nat.card J)
    (l : 3 ≤ Nat.card I) (e : D.z = P.line) (c : ∀ i t, ∀ z ∈ D.entries, Commute (P.x i t) z) :
    Amplification.Model G (Nat.card F ^ 9) := by
  obtain ⟨⟨k⟩,_⟩ := Nat.card_pos_iff.mp (show 0 < Nat.card I by omega)
  have r : 2 ≤ Nat.card {i // i ≠ k} := by rw [Index.except_one]; omega
  obtain ⟨⟨p⟩,_⟩ := Nat.card_pos_iff.mp (show 0 < Nat.card {i // i ≠ k} by omega)
  exact (m.strings b k p).certificate P h n r e c

end Array

end QIso.Supplement.CentralCoordinates
