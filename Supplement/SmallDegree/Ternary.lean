import Supplement.SmallDegree.Constant

/-!
# Support over the field of three elements

Each level in four residual dimensions has at least 21 points.
A saturated set carrying a plane contains either two disjoint
levels or the entire singular level of a split four-space.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.SmallDegree
open Module Submodule Recognition Isometry PolarPair
open Polar hiding step
universe v w u
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V}
open FullDegree Hyperbolic Index

variable [Finite V] [Finite K] (O : Model K V) (q : Nat.card K = 3) (d : finrank K V = 4)

include d q

theorem at_least_twenty_one (x : V) : 21 ≤ Nat.card (Shell O x) := by
  have a := level_floor (O := O) (Or.inl (by omega)) x
  rw [d,q] at a
  have := width_pos O
  omega

theorem plane_labels (w : width O = 1) {U : Submodule K V} (h : 2 ≤ finrank K U)
    (S : Set V) (a : ∀ x ∈ U, x ≠ 0 → ∀ z : Shell O x, z.val ∈ S) :
    33 ≤ Nat.card S := by
  by_cases t : ∀ x ∈ U, x ≠ 0 → ∀ y ∈ U, y ≠ 0 → Same O x y
  · have p : (2 : K) ≠ 0 := prime_odd (by rw [q]; decide) (by omega)
    have u := single_level p h w t
    have r : finrank K U = 2 := by have := u.small; omega
    letI : Nontrivial U := finrank_pos_iff.mp (show 0 < finrank K U by omega)
    obtain ⟨x,n⟩ := exists_ne (0 : U)
    have k := a x.val x.property (fun e => n (Subtype.ext e))
    have l : Nat.card (Shell O x.val) ≤ Nat.card S :=
      Nat.card_le_card_of_injective (fun z => ⟨z.val,k z⟩)
        (fun _ _ e => Subtype.ext (congrArg (fun z : S => z.val) e))
    have b := count_with_coset x.val u (u.1 _ x.property) rfl rfl
    have c : finrank K (perp O.B U) = 2 := by have := codimension O.B U; omega
    rw [Module.natCard_eq_pow_finrank (K := K) (V := V),
      Module.natCard_eq_pow_finrank (K := K) (V := U),
      Module.natCard_eq_pow_finrank (K := K) (V := perp O.B U),q,r,d,c] at b
    omega
  push_neg at t
  obtain ⟨x,m,n,y,l,j,e⟩ := t
  let f : Shell O x ⊕ Shell O y → S := Sum.elim
    (fun z => ⟨z.val,a x m n z⟩) (fun z => ⟨z.val,a y l j z⟩)
  have r (u : Shell O x) (v : Shell O y) (t : u.val = v.val) : False :=
    e ⟨u.property.1.symm.trans (t.symm ▸ v.property.1 : O.B u.val u.val = _),
      u.property.2.symm.trans (t.symm ▸ v.property.2 : O.q u.val = _)⟩
  have i : Function.Injective f := by
    rintro (u|v) (y|z) b
    · exact congrArg Sum.inl (Subtype.ext (congrArg (fun u : S => u.val) b))
    · exact False.elim (r u z (congrArg Subtype.val b))
    · exact False.elim (r y v (congrArg Subtype.val b.symm))
    exact congrArg Sum.inr (Subtype.ext (congrArg (fun u : S => u.val) b))
  have b := Nat.card_le_card_of_injective f i
  rw [Nat.card_sum] at b
  have := at_least_twenty_one O q d x
  have := at_least_twenty_one O q d y
  omega

end QIso.Supplement.SmallDegree
