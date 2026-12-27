import Supplement.RootAction.Sylow

/-!
# Restricting automorphisms to a root group

When the torus is cyclic, a pair stabilizer has an abelian image
on the torus. To count its kernel and prove solvability it suffices
to realize the restriction of every kernel element to the root
group by conjugation in the torus.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise
namespace QIso.Supplement
open Equiv Perm Subgroup MulAction
universe v
variable {G X A : Type v} [Group G] [Zero X] [Group A]

namespace RootAction
variable (R : RootAction G X A)
variable [Finite X] [Finite G] {p : ℕ} [Fact p.Prime] (h : Orders X A p)
  [Nontrivial X]
open Unital
local notation "P₁" => R.sylow h
local notation "P₂" => R.other h
local notation "B₀" => Unital.both P₁ P₂
local notation "F₀" => Unital.fixers P₁ P₂

theorem diagonal_eq : Unital.diagonal P₁ P₂ = R.d.range := by
  apply SetLike.ext
  intro g
  rw [Unital.diagonal,Subgroup.mem_inf,mem_stabilizer_iff,mem_stabilizer_iff,
    R.first_iff,R.second_iff,R.pair]
  rfl

theorem torus_mem (a : A) : R.d a ∈ Unital.diagonal P₁ P₂ :=
  by rw [R.diagonal_eq h]; exact ⟨a,rfl⟩

theorem diagonal_cyclic [IsCyclic A] : IsCyclic (Unital.diagonal P₁ P₂) := by
  rw [R.diagonal_eq h]
  exact isCyclic_of_surjective (MonoidHom.ofInjective R.faithful)
    (MonoidHom.ofInjective R.faithful).surjective

theorem diagonal_order : Nat.card (Unital.diagonal P₁ P₂) = Nat.card A := by
  rw [R.diagonal_eq h]
  exact (Nat.card_congr (MonoidHom.ofInjective R.faithful).toEquiv).symm

def Rigid : Prop :=
  ∀ f : F₀, ∃ a, ∀ x, f.val.val (R.u x) = R.d a * R.u x * (R.d a)⁻¹

variable [IsSimpleGroup G] (r : R.Rigid h)
include r

theorem inner (f : F₀) : ∃ a, MulAut.conj (R.d a) = f.val.val := by
  obtain ⟨a,d⟩ := r f
  have m := R.torus_mem h a
  let b : B₀ := ⟨MulAut.conj (R.d a),⟨m.1,m.2⟩⟩
  have e : b⁻¹ * f.val = 1 := by
    apply determined (R.distinct h) (R.moves h)
    intro g j
    obtain ⟨x,rfl⟩ := (R.range_u _).mp j
    change b.val⁻¹ (f.val.val (R.u x)) = _
    rw [d,←MulAut.conj_apply]
    exact MulAut.inv_apply_self G b.val _
  exact ⟨a,congrArg Subtype.val (inv_mul_eq_one.mp e)⟩

theorem abelian [IsCyclic A] (f g : F₀) : f*g = g*f := by
  obtain ⟨a,t⟩ := R.inner h r f
  obtain ⟨b,s⟩ := R.inner h r g
  have c : a*b = b*a := by
    obtain ⟨z,j⟩ := IsCyclic.exists_generator (α := A)
    obtain ⟨i,e⟩ := j a
    obtain ⟨k,u⟩ := j b
    rw [←e,←u,←zpow_add,←zpow_add,add_comm]
  apply Subtype.ext
  apply Subtype.ext
  change f.val.val * g.val.val = g.val.val * f.val.val
  rw [←t,←s,←map_mul,←map_mul,←map_mul,←map_mul,c]

theorem count [Finite A] : Nat.card F₀ ≤ Nat.card A := by
  choose k q using R.inner h r
  apply Nat.card_le_card_of_injective k
  intro f g t
  exact Subtype.ext (Subtype.ext ((q f).symm.trans (t ▸ q g)))

variable [IsCyclic A]

theorem solvable : IsSolvable (Factors.Out G) := by
  letI := R.diagonal_cyclic h
  letI := solvable_pair (R.abelian h r)
  exact to_outer (R.distinct h) (R.moves h)

theorem automorphisms [Finite A] :
    Nat.card (MulAut G) ≤ (1 + Nat.card X)^2 * (Nat.card A * Nat.card A) := by
  letI := R.diagonal_cyclic h
  apply (pair_bound (R.moves h)).trans
  change (1+Nat.card R.roots)^2 * _ ≤ _
  rw [R.roots_order]
  apply Nat.mul_le_mul_left
  refine count_fix.trans ?_
  rw [R.diagonal_order]
  exact Nat.mul_le_mul_left _ (R.count h r)

end RootAction

end QIso.Supplement
