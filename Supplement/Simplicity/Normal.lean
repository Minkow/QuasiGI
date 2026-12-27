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
universe u v w
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {x y z w : V} {g h : V ≃ₗ[K] V}

variable [Finite K] [Finite V]
theorem walk (hi : PolarRange O) {G : Type u} [Group G] (C : Cover (group O) G)
    {U W X Y : PolarPoint O} (k : U ≠ W) (e : X ≠ Y) :
    ∃ Z : PolarPoint O, ∃ a b : G,
      polarAction C a U = X ∧ polarAction C a W = Z ∧
      polarAction C b U = Z ∧ polarAction C b W = Y := by
  have both : ∃ Z : PolarPoint O, X ≠ Z ∧ Z ≠ Y ∧
      (Orth U W ↔ Orth X Z) ∧ (Orth U W ↔ Orth Z Y) := by
    by_cases l : Orth U W
    · obtain ⟨Z,i,j,h,t⟩ := common_orthogonal hi e
      exact ⟨Z,i,j.symm,iff_of_true l h,iff_of_true l t.flip⟩
    obtain ⟨Z,i,j⟩ := common_opposite hi e
    exact ⟨Z,nonorth_ne i,(nonorth_ne j).symm,iff_of_false l i,
      iff_of_false l (fun h => j h.flip)⟩
  obtain ⟨Z,i,j,h,t⟩ := both
  obtain ⟨a,r,s⟩ := polar_pairs hi C k i h
  obtain ⟨b,m,n⟩ := polar_pairs hi C k j t
  exact ⟨Z,a,b,r,s,m,n⟩

variable (hi : 5 ≤ finrank K V) (N : Subgroup (group O)) [N.Normal]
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
  obtain ⟨Z,g,f,r,s,t,u⟩ := walk (.inl hi) (identity O) k e
  have send (h : group O) :
      action O (h*a*h⁻¹) (action O h U) = action O h W := by
    rw [map_mul,map_mul,map_inv,Equiv.Perm.mul_apply,Equiv.Perm.inv_apply_self,
      Equiv.Perm.mul_apply]
  have b := send g
  have c := send f
  change action O g U = X at r
  change action O g W = Z at s
  change action O f U = Z at t
  change action O f W = Y at u
  rw [r,s] at b
  rw [t,u] at c
  refine ⟨(f*a*f⁻¹)*(g*a*g⁻¹),N.mul_mem (Subgroup.Normal.conj_mem inferInstance _ m f)
    (Subgroup.Normal.conj_mem inferInstance _ m g),?_⟩
  rw [map_mul,Equiv.Perm.mul_apply,b,c]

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
