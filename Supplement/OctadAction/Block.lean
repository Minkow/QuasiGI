import Supplement.Octads.Kernel

/-!
# The setwise stabilizer and its restriction to a block

The inner action on a block has pointwise kernel. The stabilizer
of a determining subset is unchanged on passing to the setwise
stabilizer of the block.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Witt
open Subgroup MulAction Equiv Hexagon
universe u v w

variable {G : Type v} [Group G] {X : Type u} {r : ℕ} [MulAction G X] {S : Octads X r}

def block (G : Type v) [Group G] [MulAction G X] (B : Set X) :
    SubMulAction (stabilizer G B) X where
  carrier := B
  smul_mem' := by
    intro g x h
    change g.val • x ∈ B
    have t : g.val • B = B := mem_stabilizer_iff.mp g.property
    exact t.le (Set.mem_smul_set.mpr ⟨x,h,rfl⟩)

theorem block_size (G : Type v) [Group G] [MulAction G X] (B : Set X) :
    Nat.card (block G B) = B.ncard := Nat.card_coe_set_eq B

theorem pointwise (G : Type v) [Group G] [MulAction G X] {A B : Set X}
    (u : A ⊆ B) (p : fixingSubgroup G A ≤ stabilizer G B) :
    Nat.card (fixingSubgroup (stabilizer G B)
      {y : block G B | y.val ∈ A}) = Nat.card (fixingSubgroup G A) := by
  have k : fixingSubgroup (stabilizer G B) {y : block G B | y.val ∈ A} =
      (fixingSubgroup G A).subgroupOf (stabilizer G B) := by
    ext g
    rw [mem_fixingSubgroup_iff,mem_subgroupOf,mem_fixingSubgroup_iff]
    constructor
    · exact fun h x m => congrArg Subtype.val (h ⟨x,u m⟩ m)
    exact fun h x m => Subtype.ext (h x.val m)
  rw [k]
  exact Nat.card_congr (subgroupOfEquivOfLe p).toEquiv

theorem block_kernel (G : Type v) [Group G] [MulAction G X] (B : Set X) :
    Nat.card (toPermHom (stabilizer G B) (block G B)).ker =
    Nat.card (fixingSubgroup G B) := by
  have p : fixingSubgroup G B ≤ stabilizer G B := by
    intro g h
    rw [mem_stabilizer_iff]
    ext x
    rw [Set.mem_smul_set]
    constructor
    · rintro ⟨y,u,rfl⟩
      rwa [(mem_fixingSubgroup_iff G).mp h y u]
    exact fun u => ⟨x,u,(mem_fixingSubgroup_iff G).mp h x u⟩
  rw [←pointwise G (Set.Subset.refl _) p]
  congr 2
  ext g
  rw [MonoidHom.mem_ker,mem_fixingSubgroup_iff]
  exact ⟨fun h x _ => Equiv.congr_fun h x,fun h => Equiv.ext (fun x => h x x.property)⟩

end QIso.Supplement.Witt
