import Supplement.Ovoid.Coordinates

/-!
# The generated permutation group and a root element in a two-generator subgroup
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement
open Equiv Perm Subgroup
universe v
variable {X A : Type v} [Zero X] [Group A]

namespace Ovoid
variable (C : Ovoid X A)

def group : Subgroup (Perm (Option X)) :=
  closure (Set.range C.root ∪ Set.range C.torus ∪ {C.flip})

theorem root_mem (p : X) : C.root p ∈ C.group :=
  subset_closure (Or.inl (Or.inl ⟨p,rfl⟩))

theorem torus_mem (a : A) : C.torus a ∈ C.group :=
  subset_closure (Or.inl (Or.inr ⟨a,rfl⟩))

theorem flip_mem : C.flip ∈ C.group := subset_closure (Or.inr rfl)

theorem generated {H : Subgroup (Perm (Option X))} (r : ∀ p, C.root p ∈ H)
    (d : ∀ a, C.torus a ∈ H) (w : C.flip ∈ H) : C.group ≤ H := by
  apply (closure_le H).mpr
  rintro g ((⟨p,rfl⟩|⟨a,rfl⟩)|h)
  · exact r p
  · exact d a
  · exact (show g = C.flip from h).symm ▸ w

def U (p : X) : C.group := ⟨_,C.root_mem p⟩
def D (a : A) : C.group := ⟨_,C.torus_mem a⟩
def W : C.group := ⟨_,C.flip_mem⟩

@[simp] theorem val_U (p : X) : (C.U p).val = C.root p := rfl
@[simp] theorem val_D (a : A) : (C.D a).val = C.torus a := rfl
@[simp] theorem val_W : C.W.val = C.flip := rfl

theorem U_injective : Function.Injective C.U :=
  fun _ _ e => C.root_injective (congrArg Subtype.val e)

theorem D_injective : Function.Injective C.D :=
  fun _ _ e => C.torus_injective (congrArg Subtype.val e)

@[simp] theorem U_zero : C.U 0 = 1 := Subtype.ext C.root_zero
@[simp] theorem D_one : C.D 1 = 1 := Subtype.ext C.torus_one

theorem U_mul (p q : X) : C.U p * C.U q = C.U (C.shift p q) :=
  Subtype.ext (C.root_mul p q)

theorem U_inv (p : X) : (C.U p)⁻¹ = C.U (C.opposite p) :=
  Subtype.ext (C.root_inv p)

theorem D_mul (a b : A) : C.D a * C.D b = C.D (a*b) :=
  Subtype.ext (C.torus_mul a b)

theorem D_inv (a : A) : (C.D a)⁻¹ = C.D a⁻¹ := Subtype.ext (C.torus_inv a)

theorem D_move (a : A) (p : X) :
    C.D a * C.U p * (C.D a)⁻¹ = C.U (C.stretch a p) := by
  apply Subtype.ext
  change C.torus a * C.root p * (C.torus a)⁻¹ = C.root _
  rw [torus_move,mul_inv_cancel_right]

theorem W_move (a : A) : C.W * C.D a = C.D a⁻¹ * C.W :=
  Subtype.ext (C.flip_torus a)

def diagonal : A →* C.group where
  toFun := C.D
  map_one' := C.D_one
  map_mul' a b := (C.D_mul a b).symm

variable {C} {H : Subgroup C.group}

theorem all_in (r : ∀ p, C.U p ∈ H) (t : ∀ a, C.D a ∈ H) (w : C.W ∈ H) : H = ⊤ := by
  have e : C.group ≤ H.map C.group.subtype := C.generated
    (fun p => mem_map_of_mem _ (r p)) (fun a => mem_map_of_mem _ (t a)) (mem_map_of_mem _ w)
  apply top_unique
  intro x _
  obtain ⟨y,m,d⟩ := e x.property
  exact (Subtype.ext d : y = x) ▸ m

theorem seed {p : X} {a : A} (d : C.D a ∈ H) (m : C.U p * C.W ∈ H) :
    C.U (C.shift p (C.stretch a (C.opposite p))) ∈ H := by
  have b := H.mul_mem (H.mul_mem (H.mul_mem m (H.inv_mem d)) (H.inv_mem m)) (H.inv_mem d)
  rw [D_inv, mul_assoc (C.U p),W_move,inv_inv,mul_inv_rev,←mul_assoc,←mul_assoc,
    mul_inv_cancel_right, mul_assoc (C.U p),mul_assoc (C.U p),←D_inv,U_inv,D_move,U_mul] at b
  exact b

theorem generate (C : Ovoid X A) [Finite A] [IsCyclic A] (a : A) (p : X)
    (fill : ∀ H : Subgroup C.group, (∀ t, C.D t ∈ H) →
      C.U (C.shift p (C.stretch a (C.opposite p))) ∈ H → ∀ x, C.U x ∈ H) :
    ∃ g h : C.group, closure {g,h} = ⊤ := by
  obtain ⟨t,gen⟩ := IsCyclic.exists_monoid_generator (α := A)
  let T : Subgroup C.group := closure {C.D t,C.U p * C.W}
  refine ⟨C.D t,C.U p * C.W,?_⟩
  have d : ∀ b, C.D b ∈ T := by
    intro b
    obtain ⟨k,rfl⟩ := (Submonoid.mem_powers_iff b t).mp (gen b)
    change C.diagonal (t^k) ∈ T
    rw [map_pow]
    exact T.pow_mem (subset_closure (Set.mem_insert _ _)) _
  have m : C.U p * C.W ∈ T := subset_closure (Or.inr rfl)
  have r := fill T d (seed (d a) m)
  apply all_in r d
  simpa using T.mul_mem (T.inv_mem (r p)) m

variable (C)

def roots : Subgroup C.group where
  carrier := Set.range C.U
  one_mem' := ⟨0,C.U_zero⟩
  mul_mem' := by
    rintro _ _ ⟨p,rfl⟩ ⟨q,rfl⟩
    exact ⟨_,(C.U_mul p q).symm⟩
  inv_mem' := by
    rintro _ ⟨p,rfl⟩
    exact ⟨_,(C.U_inv p).symm⟩

def Pair : Prop :=
  ∀ g : C.group, g.val none = none ∧ g.val (some 0) = some 0 ↔ ∃ a, C.D a = g

def action (k : C.Pair) : RootAction C.group X A where
  act := C.group.subtype
  roots := C.roots
  u := C.U
  d := C.diagonal
  w := C.W
  range_u _ := Iff.rfl
  top _ := rfl
  origin p := by change C.root p (some 0) = some p; rw [root_apply,C.shift_zero]
  exchange := rfl
  pair := k
  faithful := C.D_injective
  normalizes a p := ⟨_,(C.D_move a p).symm⟩

end Ovoid

end QIso.Supplement
