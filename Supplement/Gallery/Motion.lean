import Supplement.Gallery.Root

/-!
# Moving subgroups along an apartment

Use the left conjugation action. All statements here concern
subgroups of the ambient group, including the comparisons
between intersections in different chambers.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Hexagon
open Subgroup MulAction
universe v
variable {K F G : Type v} [Field K] [Field F] [Group G]

variable {U V : Subgroup G} {a : MulAut G} {g x : G}

theorem aut_mem : a x ∈ a • U ↔ x ∈ U := by
  rw [mem_pointwise_smul_iff_inv_smul_mem,MulAut.smul_def,MulAut.inv_apply_self]

theorem aut_le (a : MulAut G) (h : U ≤ V) : a • U ≤ a • V :=
  pointwise_smul_le_pointwise_smul_iff.mpr h

theorem aut_inf (a : MulAut G) (U V : Subgroup G) :
    a • (U ⊓ V) = (a • U) ⊓ (a • V) := by
  ext x
  simp only [mem_pointwise_smul_iff_inv_smul_mem,mem_inf]

theorem aut_card (a : MulAut G) (U : Subgroup G) :
    Nat.card (a • U : Subgroup G) = Nat.card U :=
  card_map_of_injective (f := a.toMonoidHom) a.injective

def move (g : G) (U : Subgroup G) : Subgroup G := MulAut.conj g • U

theorem move_mem : x ∈ move g U ↔ g⁻¹*x*g ∈ U := by
  rw [move,mem_pointwise_smul_iff_inv_smul_mem,MulAut.smul_def,←map_inv,
    MulAut.conj_apply,inv_inv]

theorem move_intro (g : G) (m : x ∈ U) : g*x*g⁻¹ ∈ move g U :=
  (aut_mem (a := MulAut.conj g)).mpr m

theorem move_mul (g h : G) (U : Subgroup G) :
    move (g*h) U = move g (move h U) := by rw [move,map_mul,mul_smul]; rfl

@[simp] theorem move_one (U : Subgroup G) : move 1 U = U := by rw [move,map_one,one_smul]

@[simp] theorem move_inv (g : G) (U : Subgroup G) : move g⁻¹ (move g U) = U := by
  rw [←move_mul,inv_mul_cancel,move_one]

@[simp] theorem move_card (g : G) (U : Subgroup G) : Nat.card (move g U) = Nat.card U :=
  aut_card _ _

theorem move_le (g : G) (h : U ≤ V) : move g U ≤ move g V := aut_le _ h

theorem move_iff : move g U = U ↔ g ∈ U.normalizer := by
  constructor
  · intro h
    apply mem_normalizer_iff.mpr
    intro y
    have b : y ∈ U ↔ g * y * g⁻¹ ∈ move g U := (aut_mem (a := MulAut.conj g)).symm
    rwa [h] at b
  intro h
  ext y
  rw [move_mem]
  exact (mem_normalizer_iff''.mp h y).symm

theorem aut_move (a : MulAut G) (g : G) (U : Subgroup G) :
    a • move g U = move (a g) (a • U) := by
  ext x
  obtain ⟨y,rfl⟩ := a.surjective x
  rw [aut_mem,move_mem,move_mem,←map_inv,←map_mul,←map_mul,aut_mem]

end QIso.Supplement.Hexagon
