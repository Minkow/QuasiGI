import Supplement.OrbitLabels.Action
import Quasigroup.FibrePinMark

/-!
# From a batch mark to a single simple factor

The orbit by the other factors makes the stabilizer exactly the
kernel of one coordinate. The test is only for equal base images.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.OrbitLabels
open Subgroup Equiv Consistency Glue Glue.Active
universe u
open FibreAction
variable {I G H : Type u} [Group G] [Group H] {T : I → Type u} [∀ i, Group (T i)]
  {π : H →* G}

variable (D : Extension T π) (B : Board H)
  [Fintype I] [∀ i, IsSimpleGroup (T i)] (na : ∀ i, Diagonal.Nonabelian (T i))

/-- A batch label can distinguish more than the selected coordinate.
We only require the implication from a fixed label to a trivial entry. -/
def Sees (D : Extension T π) (B : Board H) (y : I → B.X) : Prop :=
  ∀ i (x : ∀ i, T i), B.act (D.shift x) (y i) = y i → x i = 1

variable {D B} {y : I → B.X} (read : Sees D B y)
include read

theorem fixes (i : I) (x : ∀ i, T i) :
    action D B na (D.shift x) (mark D B i (y i)) = mark D B i (y i) ↔ x i = 1 := by
  change post D B na _ _ = _ ↔ _
  rw [post_mark,D.move_shift,Perm.one_apply,eq_comm,same_mark]
  constructor
  · rintro ⟨z,hz,h⟩
    have a := read i (z⁻¹*x) (by
      rw [map_mul,map_inv,map_mul,map_inv,Perm.mul_apply,←h,Perm.inv_apply_self])
    rwa [Pi.mul_apply,Pi.inv_apply,hz,inv_one,one_mul] at a
  exact fun hx => ⟨x,hx,rfl⟩

theorem detects (i : I) (a b : H) :
    D.same i a b ↔ π a = π b ∧
      action D B na a (mark D B i (y i)) = action D B na b (mark D B i (y i)) := by
  constructor
  · rintro ⟨x,rfl,hx⟩
    rw [map_mul,map_mul,D.projected,mul_one,Perm.mul_apply,(fixes na read i x).mpr hx]
    exact ⟨rfl,rfl⟩
  rintro ⟨p,q⟩
  obtain ⟨x,rfl⟩ := (D.adjust a b).mp p
  rw [map_mul,Perm.mul_apply] at q
  exact ⟨x,rfl,(fixes na read i x).mp ((action D B na a).injective q.symm)⟩

def direct (read : Sees D B y) : FibreNode.Route D na (Label D B) where
  move := action D B na
  root i := mark D B i (y i)
  same := detects na read
  owner := Sigma.fst
  land _ _ := rfl

omit read in
theorem from_batches {K : I → Type u} [∀ i, Group (K i)] [∀ i, Finite (K i)]
    (F : SimpleBuild K) {A : Extension K π} (d : Detects A B) :
    Sees (F.flat A) B (fun i => FibrePin.mark A B i.1 d) := by
  intro i x h
  have e := (FibrePin.marked A B i.1 d (F.pack.symm x)).mp h
  have a := congrArg (F.unpack i) e
  change F.pack (F.pack.symm x) i = _ at a
  rwa [F.pack.apply_symm_apply,map_one] at a

end QIso.Supplement.OrbitLabels
