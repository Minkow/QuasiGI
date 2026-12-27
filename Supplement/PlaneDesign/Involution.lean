import Supplement.PlaneDesign.Line
import Supplement.PlaneDesign.Free

/-!
# An involution cannot have exactly two fixed letters

Take a block through one of the two letters and avoiding
the other. The intersection with its image is stable and
has even size, but just one fixed point.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Witt
open Subgroup MulAction Equiv Hexagon
universe u v w

variable {G : Type v} [Group G] {X : Type u} [MulAction G X] {S : Octads X 0}
variable [Finite X]

theorem Preserves.not_two (d : Preserves G S) {a : G} (h : orderOf a = 2) :
    Nat.card (Function.fixedPoints (toPermHom G X a)) ≠ 2 := by
  rw [Nat.card_coe_set_eq]
  intro m
  obtain ⟨x,y,n,u⟩ := Set.ncard_eq_two.mp m
  obtain ⟨B,b,l,v⟩ := S.avoid n
  have w : a • x = x := show x ∈ Function.fixedPoints (toPermHom G X a) by rw [u]; simp
  have e (z : X) : a • (a • z) = z := by
    rw [smul_smul,←pow_two,←h,pow_orderOf_eq_one,one_smul]
  have q : x ∈ B ∩ (a • B) := ⟨l,Set.mem_smul_set.mpr ⟨x,l,w⟩⟩
  have t := S.even_meet b (d a b) q
  have p := stable_dvd h ((B ∩ (a • B)) \ {x}) (by
    rintro z ⟨⟨r,⟨z',k,i⟩⟩,j⟩
    refine ⟨⟨?_,Set.mem_smul_set.mpr ⟨z,r,rfl⟩⟩,?_⟩
    · rw [←i,e]; exact k
    intro l
    exact j ((e z).symm.trans ((congrArg (a • ·) (show a • z = x from l)).trans w)))
    (by
      rintro z ⟨k,l⟩ r
      have o : z ∈ Function.fixedPoints (toPermHom G X a) := r
      rw [u] at o
      exact (Set.mem_insert_iff.mp o).elim l (fun b => v ((Set.mem_singleton_iff.mp b) ▸ k.1)))
  rw [Set.ncard_diff (Set.singleton_subset_iff.mpr q),Set.ncard_singleton] at p
  omega

end QIso.Supplement.Witt
