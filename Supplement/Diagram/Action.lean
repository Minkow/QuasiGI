import Supplement.Diagram.Leaves
import Supplement.RankOne.Small

/-!
# Restriction to at most four leaves

The diagram action and the induced action on the leaves have the
same kernel. This allows all diagram permutations on the leaves,
including permutations that mix root lengths.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Diagram
open Equiv Subgroup
universe u v
variable {I : Type u} {G : Type v} [Group G] {D : I → I → Prop}

structure Small (D : I → I → Prop) : Prop where
  symm : ∀ i j, D i j → D j i
  peel : Peels D
  few : Nat.card (Leaves D) ≤ 4

variable (f : G →* Perm I)

def Preserves (f : G →* Perm I) (D : I → I → Prop) : Prop :=
  ∀ g : G, ∀ i j, D (f g i) (f g j) ↔ D i j

def restrict (h : Preserves f D) : G →* Perm (Leaves D) where
  toFun g := Equiv.subtypeEquiv (f g) (carried _ (h g))
  map_one' := by
    ext i
    change f 1 i.val = i.val
    rw [map_one,Perm.one_apply]
  map_mul' g k := by
    ext i
    change f (g*k) i.val = f g (f k i.val)
    rw [map_mul,Perm.mul_apply]

variable {f}

theorem Small.kernel (q : Small D) (h : Preserves f D) :
    (restrict f h).ker = f.ker := by
  ext g
  rw [MonoidHom.mem_ker,MonoidHom.mem_ker]
  constructor
  · intro b
    apply fixed q.symm q.peel _ (fun i j => (h g i j).mpr)
    intro i l
    exact congrArg Subtype.val (Equiv.congr_fun b ⟨i,l⟩)
  intro b
  apply Equiv.ext
  intro i
  exact Subtype.ext (Equiv.congr_fun b i.val)

variable [Finite I]

theorem Small.solvable (q : Small D) (h : Preserves f D) (b : IsSolvable f.ker) :
    IsSolvable G := by
  letI := RankOne.perm q.few
  apply solvable_of_ker_le_range f.ker.subtype (restrict f h)
  rw [q.kernel h,Subgroup.range_subtype]

theorem Small.factorial (q : Small D) (h : Preserves f D) :
    f.ker.index ≤ (Nat.card (Leaves D)).factorial := by
  rw [←q.kernel h,index_ker]
  apply le_trans (restrict f h).range.card_le_card_group
  rw [Nat.card_perm]

theorem Small.index (q : Small D) (h : Preserves f D) : f.ker.index ≤ 24 :=
  (q.factorial h).trans ((Nat.factorial_le q.few).trans (by decide))

end QIso.Supplement.Diagram
