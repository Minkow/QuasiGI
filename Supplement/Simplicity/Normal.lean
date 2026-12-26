import Supplement.Simplicity.Points

/-!
# Normal subgroups on singular points

One moved pair supplies an entire orbital by normality. Either
orbital connects every two vertices, so a noncentral normal subgroup
is transitive.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Simplicity
open Module Submodule Subgroup Recognition Isometry PolarPair
open Polar hiding step
universe v w
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {x y z w : V} {g h : V ≃ₗ[K] V}

variable [Finite K] [Finite V] (hi : 7 ≤ finrank K V)
  (N : Subgroup (group O)) [N.Normal]
include hi

theorem transitive (nc : ¬ N ≤ Subgroup.center (group O)) (X Y : PolarPoint O) :
    ∃ g ∈ N, action O g X = Y := by
  by_cases e : X = Y
  · exact ⟨1,N.one_mem,by rw [map_one,e]; rfl⟩
  obtain ⟨a,m,n⟩ := Set.not_subset.mp nc
  have moved : ¬∀ U, action O a U = U := fun t => n (central hi t)
  obtain ⟨U,v⟩ := not_forall.mp moved
  let W := action O a U
  have k : U ≠ W := Ne.symm v
  have send (B C : PolarPoint O) (d : B ≠ C) (p : Orth U W ↔ Orth B C) :
      ∃ g ∈ N, action O g B = C := by
    obtain ⟨g,b,c⟩ := polar_pairs hi (identity O) k d p
    refine ⟨g*a*g⁻¹,Subgroup.Normal.conj_mem inferInstance _ m g,?_⟩
    change action O g U = B at b
    rw [←b,map_mul,map_mul,map_inv,Equiv.Perm.mul_apply,Equiv.Perm.inv_apply_self,
      Equiv.Perm.mul_apply]
    exact c
  have both : ∃ Z : PolarPoint O, X ≠ Z ∧ Y ≠ Z ∧
      (Orth U W ↔ Orth X Z) ∧ (Orth U W ↔ Orth Y Z) := by
    by_cases l : Orth U W
    · obtain ⟨Z,i,j,h,t⟩ := common_orthogonal hi X Y
      exact ⟨Z,i,j,iff_of_true l h,iff_of_true l t⟩
    obtain ⟨Z,i,j⟩ := common_opposite hi e
    exact ⟨Z,nonorth_ne i,nonorth_ne j,iff_of_false l i,iff_of_false l j⟩
  obtain ⟨Z,i,j,h,t⟩ := both
  obtain ⟨g,mg,eg⟩ := send X Z i h
  obtain ⟨f,mf,ef⟩ := send Y Z j t
  refine ⟨f⁻¹*g,N.mul_mem (N.inv_mem mf) mg,?_⟩
  rw [map_mul,map_inv,Equiv.Perm.mul_apply,eg,←ef,Equiv.Perm.inv_apply_self]

theorem move_point (nc : ¬ N ≤ Subgroup.center (group O)) (s : Singular O x) (n : x ≠ 0)
    (u : Singular O y) (k : y ≠ 0) :
    ∃ g ∈ N, ∃ c : K, c ≠ 0 ∧ g.val x = c • y := by
  let X : PolarPoint O := Point.ofVec K n s
  let Y : PolarPoint O := Point.ofVec K k u
  obtain ⟨g,t,h⟩ := transitive hi N nc X Y
  have a : g.val x ∈ (action O g X).line :=
    (identity O).act_mem (polar_admits O) g (Point.ofVec_mem K n s)
  rw [h] at a
  obtain ⟨c,b⟩ := mem_span_singleton.mp (show g.val x ∈ (K ∙ y : Submodule K V) from a)
  exact ⟨g,t,c,fun e => (g.val.map_ne_zero_iff.mpr n) (by rw [←b,e,zero_smul]),b.symm⟩

end QIso.Supplement.Simplicity
