import Supplement.Recognition.IndexStep
import Supplement.Faces.Neighbor

/-!
# Counting the orbit of one further projective direction

The pointwise stabilizer of W can send a chosen vector in U
outside W to every required direction, up to a nonzero scalar.
One coset accounts for at most |U|-|W| vectors. This avoids
a transitivity assumption on nonzero vectors in the residue.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Recognition
open Module Submodule Isometry Polar
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {U W : Submodule K V} {x y : V}

variable [Finite V] {T : Subgroup (V ≃ₗ[K] V)} {A : Subgroup T}

theorem outside_card (l : W ≤ U) :
    Nat.card ((U : Set V) \ (W : Set V) : Set V) + Nat.card W ≤ Nat.card U := by
  let S : Set V := (U : Set V) \ (W : Set V)
  let f : S ⊕ W → U := Sum.elim (fun z => ⟨z.val,z.property.1⟩) (fun w => ⟨w.val,l w.property⟩)
  have i : Function.Injective f := by
    rintro (a|a) (b|b) e
    · exact congrArg Sum.inl (Subtype.ext (congrArg (fun u : U => u.val) e))
    · exact (a.property.2 ((show a.val = b.val from congrArg Subtype.val e).symm ▸ b.property)).elim
    · exact (b.property.2 ((show b.val = a.val from congrArg Subtype.val e.symm).symm ▸ a.property)).elim
    exact congrArg Sum.inr (Subtype.ext (congrArg (fun u : U => u.val) e))
  simpa only [Nat.card_sum] using Nat.card_le_card_of_injective f i

def sweep (T : Subgroup (V ≃ₗ[K] V)) (U W : Submodule K V) : Set V :=
  {y | ∃ g : fixing T W, ∃ x ∈ U, x ∉ W ∧ g.val.val x = y}

theorem sweep_bound (s : Preserves A U) (W : Submodule K V) :
    Nat.card (sweep T U W) ≤ A.relIndex (fixing T W) *
      Nat.card ((U : Set V) \ (W : Set V) : Set V) := by
  letI := Implementer.finiteLinear K V
  let B := fixing T W
  let H := A.comap B.subtype
  choose r e using (QuotientGroup.mk_surjective (s := H))
  let S : Set V := (U : Set V) \ (W : Set V)
  let f : (B ⧸ H) × S → sweep T U W := fun z =>
    ⟨_,r z.1,z.2.val,z.2.property.1,z.2.property.2,rfl⟩
  have onto : Function.Surjective f := by
    rintro ⟨_,g,x,m,n,rfl⟩
    let q : B ⧸ H := QuotientGroup.mk g
    let a : B := (r q)⁻¹*g
    have k : a ∈ H := (QuotientGroup.eq (s := H) (a := r q) (b := g)).mp (e q)
    have j : a.val.val x ∉ W := by
      intro h
      have t := a.property _ h
      exact n ((a.val.val.injective (show a.val.val (a.val.val x) = a.val.val x from t)) ▸ h)
    refine ⟨(q,⟨a.val.val x,s _ k _ m,j⟩),Subtype.ext ?_⟩
    change (r q).val.val ((r q).val.val.symm (g.val.val x)) = g.val.val x
    rw [LinearEquiv.apply_symm_apply]
  have t := Nat.card_le_card_of_surjective f onto
  rw [Nat.card_prod] at t
  exact t

variable [Finite K]

theorem sweep_step (hi : 5 ≤ finrank K V)
    {A : Subgroup (Derived O)} (a : Preserves A U) (s : Totally O U) (l : W ≤ U)
    (room : 2 * finrank K W + 3 ≤ finrank K V) (m : x ∈ U) (n : x ∉ W) :
    Nat.card K ^ (finrank K V - finrank K U - finrank K W - 1) ≤
      A.relIndex (fixing (Derived O) W) := by
  letI : FiniteDimensional K V := Module.Finite.of_finite
  have orth : U ≤ perp O.B W := fun v h y e => s.1 v h _ (l e)
  have b : Nat.card (perp O.B W) ≤ Nat.card (perp O.B U) +
      Nat.card (sweep (Derived O) U W) * Nat.card K := by
    apply FullDegree.slice s x orth
    intro y hy o b q
    have k : y ∉ W := fun e => o (s.1 _ (l e))
    have p : Extends O W x := ⟨n,s.singular m,orth m⟩
    have r : Extends O W y := ⟨k,⟨b.trans p.good.1,q.trans p.good.2⟩,hy⟩
    obtain ⟨g,h,c,t,v⟩ := Faces.swing (Or.inl hi) p r (Or.inl room)
    refine ⟨⟨g,h⟩,c⁻¹ • x,U.smul_mem _ m,fun e => n ?_,?_⟩
    · simpa only [smul_inv_smul₀ t] using W.smul_mem c e
    rw [map_smul,v,inv_smul_smul₀ t]
  let S : Set V := (U : Set V) \ (W : Set V)
  have pos : 0 < Nat.card S := by
    letI : Nonempty S := ⟨⟨x,m,n⟩⟩
    exact Nat.card_pos
  have p := outside_card l
  rw [Module.natCard_eq_pow_finrank (K := K) (V := W),
    Module.natCard_eq_pow_finrank (K := K) (V := U)] at p
  have dim (D : Submodule K V) : Nat.card (perp O.B D) =
      Nat.card K ^ (finrank K V - finrank K D) := by
    rw [Module.natCard_eq_pow_finrank (K := K) (V := perp O.B D),
      codimension O.B D |>.symm,Nat.add_sub_cancel_left]
  rw [dim,dim] at b
  have z := (cancel_sizes Nat.card_pos s.small (dimension_lt l m n) p b).trans (sweep_bound a W)
  rw [Nat.mul_comm (A.relIndex _)] at z
  exact Nat.le_of_mul_le_mul_left z pos

end QIso.Supplement.Recognition
