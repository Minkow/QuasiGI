import Supplement.Simplicity.Normal
import Supplement.Simplicity.Generation

/-!
# Concentrating the quotient at one singular line

If the kernel moves a point, the image of every translation can be
represented at any prescribed singular line. These images form a
group of nilpotency class at most two.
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

variable [Finite V] {T : Type w} [Group T]

def radical (s : Singular O x) : Subgroup (group O) where
  carrier := {g | At O x g.val}
  one_mem' := ⟨0,0,O.B.zero_right _,(zero_long O x).slide⟩
  mul_mem' l m := At.mul s l m
  inv_mem' := by
    intro a l
    letI := Implementer.finiteLinear K V
    have p (n : ℕ) : At O x (a^n).val := by
      induction n with
      | zero =>
        rw [pow_zero]
        exact ⟨0,0,O.B.zero_right _,(zero_long O x).slide⟩
      | succ n ih =>
        rw [pow_succ]
        exact At.mul s ih l
    have e : a^(orderOf a - 1) = a⁻¹ := by
      rw [←mul_eq_one_iff_eq_inv,←pow_succ,Nat.sub_add_cancel (orderOf_pos a),pow_orderOf_eq_one]
    rw [←e]
    exact p _

omit [Finite V] in
theorem triple (s : Singular O x) (a b c : group O)
    (u : At O x a.val) (v : At O x b.val) (t : At O x c.val) : c*⁅a,b⁆ = ⁅a,b⁆*c := by
  obtain ⟨_,r⟩ := At.central s u v
  exact Subtype.ext (r.slide.commutes (inside O c.property) (t.fixes s) (map_zero _)).eq

variable [Finite K] (hi : 7 ≤ finrank K V) (π : group O →* T)
  (nc : ¬ π.ker ≤ Subgroup.center (group O))

include hi nc

theorem at_line (s : Singular O x) (n : x ≠ 0) (a : group O)
    (k : a.val ∈ generators O) : π a ∈ (radical s).map π := by
  obtain ⟨_,y,m,u,t⟩ := k
  obtain ⟨g,b,c,h,e⟩ := move_point hi π.ker nc u m s n
  have p := t.move (inside O g.property)
  rw [e] at p
  refine ⟨g*a*g⁻¹,p.rescale h,?_⟩
  rw [map_mul,map_mul,map_inv,MonoidHom.mem_ker.mp b,one_mul,inv_one,mul_one]

theorem concentrated (onto : Function.Surjective π) (s : Singular O x) (n : x ≠ 0) :
    (radical s).map π = ⊤ := by
  let H := ((radical s).map π).comap π
  have e : group O ≤ H.map (group O).subtype := by
    change Recognition.Derived O ≤ _
    rw [←generates hi O]
    apply (Subgroup.closure_le _).mpr
    intro a h
    exact ⟨⟨a,h.1⟩,at_line hi π nc s n _ h,rfl⟩
  apply top_unique
  intro y _
  obtain ⟨z,rfl⟩ := onto y
  exact (Subgroup.mem_map_iff_mem (f := (group O).subtype) Subtype.coe_injective).mp
    (e z.property)

theorem quotient_commutes (onto : Function.Surjective π) (s : Singular O x) (n : x ≠ 0) :
    ∀ a b : T, ⁅a,b⁆ ∈ Subgroup.center T := by
  have e := concentrated hi π nc onto s n
  have lift (a : T) : ∃ r : group O, r ∈ radical s ∧ π r = a :=
    Subgroup.mem_map.mp (show a ∈ (radical s).map π by rw [e]; trivial)
  intro a b
  apply Subgroup.mem_center_iff.mpr
  intro c
  obtain ⟨r,u,rfl⟩ := lift a
  obtain ⟨f,v,rfl⟩ := lift b
  obtain ⟨g,t,rfl⟩ := lift c
  rw [←map_commutatorElement,←map_mul,←map_mul,triple s r f g u v t]

end QIso.Supplement.Simplicity
