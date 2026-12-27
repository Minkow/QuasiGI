import Supplement.TableWeight.Transitive
import Supplement.TableWeight.Lifts
import Supplement.TableWeight.Cuts
import Supplement.JointWeight.Orbit

/-!
# Charge retained and missing marks on the same orbit

An axis contained in the stabilizer image is retained. All other
axes use the two projection orders. The two costs multiply at the
level of the orbit sizes, even for intransitive groups.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.TableWeight
open Equiv Finset Subgroup Diagonal Overlap Overlap.Axes Primitive Factors
universe u
variable {k : ℝ}
variable {I : Type u} {T : I → Type u} [∀ i, Group (T i)] {G : Type u} [Group G]
    {α : Type u} (ρ : G →* Perm α) (π : G →* (∀ i, T i))
    [LinearOrder I] [∀ i, IsSimpleGroup (T i)] [∀ i, Finite (T i)]

variable [Fintype α]

def cost (x : α) (i : I) : ℝ :=
  if x ∈ points ρ π i then
    if Contained ((fixed ρ x).map π) i then (4/3)*value (T i) else 2*value (T i)
  else 0

variable [Finite G] [IsSolvable π.ker] (order : Priced weight.{u}) (jp : LinearPrice weight.{u} k)

include order jp in
theorem retained_cost (onto : Function.Surjective π) (nonab : ∀ i, Nonabelian (T i))
    (x : α) (S : Finset I) (sub : ∀ i ∈ S, Contained ((fixed ρ x).map π) i)
    (moves : ∀ i ∈ S, x ∈ points ρ π i) :
    ∑ i ∈ S, value (T i) ≤ k * lg (Nat.card ↥((partition ρ π).Fibre (cell ρ π x))) := by
  let P := partition ρ π
  let b := cell ρ π x
  let K := P.stabilizer b
  let H := π.ker.subgroupOf K
  letI : Nonempty α := ⟨x⟩
  letI : Nonempty ↥(P.Fibre b) := P.one_fibre b
  let e : H ≃* π.ker := Subgroup.subgroupOfEquivOfLe (show π.ker ≤ K from
    (Cells.inside _ _).trans (P.kernel_le b))
  letI : IsSolvable H := solvable_of_solvable_injective (f := e.toMonoidHom) e.injective
  have le (i) (hi : i ∈ S) : line π i ≤ K := retained_line ρ π x i (sub i hi)
  have joint := retained π onto S le
  have zero (i) (_ : i ∈ S) : H ≤ (restrict (coord π) K i).ker := by
    intro k hk
    change π k.val i = 1
    rw [MonoidHom.mem_ker.mp (show k.val ∈ π.ker from hk),Pi.one_apply]
  have acts (i) (hi : i ∈ S) : (P.localAction b).ker ≤ (restrict (coord π) K i).ker := by
    by_contra bad
    obtain ⟨g,hg,ne⟩ := (marked _ _).mp (moves i hi)
    exact ne (P.fixpoint (le i hi g.property)
      (hidden π onto i (nonab i) (le i hi) (P.localAction b).ker bad hg))
  exact transitive order jp nonab joint (orbit_transitive ρ π x) zero acts

include order jp in
theorem point [Fintype I] (onto : Function.Surjective π) (nonab : ∀ i, Nonabelian (T i))
    (x : α) : ∑ i, cost ρ π x i ≤ (4/3*k) * lg (Fintype.card α) := by
  let H := (fixed ρ x).map π
  let S := univ.filter fun i => x ∈ points ρ π i
  let p := Contained H
  have keep := retained_cost ρ π order jp onto nonab x (S.filter p)
    (fun _ hi => (mem_filter.mp hi).2) (fun _ hi => (mem_filter.mp (mem_filter.mp hi).1).2)
  have miss := missing_cost H nonab S
  haveI : Nonempty ↥((partition ρ π).Fibre (cell ρ π x)) := ⟨⟨x,rfl⟩⟩
  have eq := congrArg lg (JointWeight.orbit_product ρ π onto x)
  rw [lg_mul Nat.card_pos (Nat.pos_of_ne_zero H.index_ne_zero_of_finite)] at eq
  have low : 0 ≤ lg H.index := Real.logb_nonneg (by norm_num)
    (by exact_mod_cast Nat.pos_of_ne_zero H.index_ne_zero_of_finite)
  have size := monotone (Nat.pos_of_ne_zero (fixed ρ x).index_ne_zero_of_finite)
    (fixed_index ρ x)
  have split : (∑ i, cost ρ π x i) =
      (4/3) * ∑ i ∈ S.filter p, value (T i) +
      2 * ∑ i ∈ S.filter (fun i => ¬ p i), value (T i) := by
    rw [mul_sum,mul_sum,sum_filter p,sum_filter (fun i => ¬ p i),←sum_add_distrib]
    unfold cost
    rw [←sum_filter]
    apply sum_congr rfl
    intro i _
    change (if p i then _ else _) = _
    by_cases a : p i <;> simp [a]
  rw [split,←Nat.card_eq_fintype_card]
  exact (add_le_add (mul_le_mul_of_nonneg_left keep (by norm_num : (0:ℝ) ≤ 4/3))
    (mul_le_mul_of_nonneg_left miss (by norm_num : (0:ℝ) ≤ 2))).trans
    (by
      have b := mul_le_mul_of_nonneg_left size (by linarith [jp.floor] : 0 ≤ k)
      have d := mul_le_mul_of_nonneg_right jp.floor low
      have e := congrArg (fun x : ℝ => k*x) eq
      linarith only [b,d,e])

end QIso.Supplement.TableWeight
