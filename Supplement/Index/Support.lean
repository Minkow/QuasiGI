import Supplement.Index.Annihilator

/-!
# Counting characters supported by a permutation action

Only characters trivial on some point stabilizer count. Conjugation
shows that one test per orbit suffices. The sum of stabilizer indices
then pays for every such character, without a splitting field.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Index
open Subgroup MulAction
universe u v w
variable {G : Type u} [Group G] {Z : Type v} [CommGroup Z] {X : Type w} [MulAction G X]

abbrev Support (G : Type u) [Group G] (X : Type w) [MulAction G X]
    (Z : Type v) [CommGroup Z] :=
  {χ : G →* Z // ∃ x : X, stabilizer G x ≤ χ.ker}

theorem supported_at {x y : X} (χ : G →* Z) (s : stabilizer G x ≤ χ.ker)
    (m : y ∈ orbit G x) : stabilizer G y ≤ χ.ker := by
  obtain ⟨g,rfl⟩ := m
  rw [stabilizer_smul_eq_stabilizer_map_conj]
  rintro _ ⟨b,p,rfl⟩
  exact (inferInstance : χ.ker.Normal).conj_mem _ (s p) g

variable [Finite G] [Finite X] [Finite Z]
attribute [local instance] finiteHom

theorem except_one {A : Type u} [Finite A] (x : A) :
    Nat.card {y : A // y ≠ x} = Nat.card A - 1 := by
  letI := Fintype.ofFinite A
  rw [←Nat.card_congr (Equiv.optionSubtypeNe x)]
  simp [Nat.card_eq_fintype_card]

theorem short_orbits {r : ℕ} (c : PrimeLine Z) (b : ∀ x : X, (stabilizer G x).index ≤ r) :
    r * (Nat.card (Support G X Z) - 1) ≤ (r-1) * Nat.card X := by
  cases isEmpty_or_nonempty X with
  | inl e =>
    haveI : IsEmpty (Support G X Z) := ⟨fun χ => χ.property.elim fun x _ => isEmptyElim x⟩
    simp
  | inr e =>
    obtain ⟨x⟩ := e
    let a : Support G X Z := ⟨1,x,fun _ _ => rfl⟩
    let U (w : orbitRel.Quotient G X) : Characters Z (stabilizer G w.out) :=
      ⟨1,fun _ _ => rfl⟩
    let F (w : orbitRel.Quotient G X) := {χ : Characters Z (stabilizer G w.out) // χ ≠ U w}
    let t : (Σ w, F w) → {χ : Support G X Z // χ ≠ a} := fun g =>
      ⟨⟨g.2.val.val,g.1.out,g.2.val.property⟩,fun h =>
        g.2.property (Subtype.ext (congrArg (fun v : Support G X Z => v.val) h))⟩
    have onto : Function.Surjective t := by
      rintro ⟨⟨χ,y,h⟩,n⟩
      let z : orbitRel.Quotient G X := Quotient.mk _ y
      have m : z.out ∈ orbit G y := orbitRel_apply.mp (Quotient.exact (Quotient.out_eq z))
      exact ⟨⟨z,⟨χ,supported_at χ h m⟩,fun e => n (Subtype.ext (congrArg (fun v : Characters Z (stabilizer G z.out) => v.val) e))⟩,rfl⟩
    letI := Fintype.ofFinite (orbitRel.Quotient G X)
    rw [←except_one a]
    apply (Nat.mul_le_mul_left _ (Nat.card_le_card_of_surjective t onto)).trans
    rw [Nat.card_congr (selfEquivSigmaOrbits G X),Nat.card_sigma,Nat.card_sigma,
      Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro w _
    rw [Nat.card_congr (orbitEquivQuotientStabilizer G w.out),←Subgroup.index_eq_card]
    unfold F
    rw [except_one]
    apply (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (character_count c _) 1)).trans
    rw [Nat.mul_sub,Nat.sub_mul,one_mul,mul_one]
    exact Nat.sub_le_sub_left (b w.out) _

theorem support_bound (G : Type u) [Group G] [Finite G] (X : Type w) [MulAction G X]
    [Finite X] (c : PrimeLine Z) : Nat.card (Support G X Z) ≤ Nat.card X := by
  cases isEmpty_or_nonempty X with
  | inl e =>
    haveI : IsEmpty (Support G X Z) := ⟨fun χ => χ.property.elim fun x _ => isEmptyElim x⟩
    simp
  | inr e =>
    have b (x : X) : (stabilizer G x).index ≤ Nat.card X := by
      rw [Subgroup.index_eq_card,←Nat.card_congr (orbitEquivQuotientStabilizer G x)]
      exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    have t := short_orbits c b
    rw [mul_comm (Nat.card X - 1)] at t
    have h : 0 < Nat.card X := Nat.card_pos
    have a := Nat.le_of_mul_le_mul_left t h
    omega

end QIso.Supplement.Index
