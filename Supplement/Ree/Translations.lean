import Supplement.Ree.Traces

/-!
# Translations and dilations in the finite Ree chart

An element with first coordinate a cubes to the central
translation with parameter minus a raised to 2 + θ.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Ree
universe v
variable {K : Type v} [Field K] [CharP K 3]
variable (S : Twist K)

def shift (p q : Triple K) : Triple K :=
  (q.1+p.1, q.2.1+p.2.1+q.1*S.σ p.1,
    q.2.2+p.2.2+q.1*p.2.1-q.2.1*p.1-q.1*middle S p.1)

def opposite (p : Triple K) : Triple K :=
  (-p.1,-p.2.1+middle S p.1,-p.2.2)

@[simp] theorem shift_zero (p : Triple K) : shift S p 0 = p := by simp [shift]
@[simp] theorem zero_shift (p : Triple K) : shift S 0 p = p := by simp [shift]

@[simp] theorem shift_opposite (p : Triple K) : shift S p (opposite S p) = 0 := by
  simp only [shift,opposite,middle,Prod.mk_eq_zero]
  exact ⟨by ring,by ring,by ring⟩

@[simp] theorem opposite_shift (p : Triple K) : shift S (opposite S p) p = 0 := by
  simp only [shift,opposite,middle,map_neg,Prod.mk_eq_zero]
  exact ⟨by ring,by ring,by ring⟩

theorem shift_assoc (p q r : Triple K) :
    shift S p (shift S q r) = shift S (shift S p q) r := by
  simp only [shift,middle,map_add,Prod.mk.injEq]
  exact ⟨by ring,by ring,by ring⟩

theorem cube (p : Triple K) :
    shift S (shift S p p) p = (0,0,-high S p.1) := by
  simp only [shift,high,middle,map_add,Prod.mk.injEq]
  refine ⟨?_,?_,?_⟩ <;> apply sub_eq_zero.mp <;> ring_nf <;> simp [three]

def stretch (a : K) (p : Triple K) : Triple K :=
  (a*p.1, middle S a*p.2.1, high S a*p.2.2)

@[simp] theorem stretch_one (p : Triple K) : stretch S 1 p = p := by simp [stretch]
@[simp] theorem stretch_zero (a : K) : stretch S a 0 = 0 := by simp [stretch]

theorem stretch_mul (a b : K) (p : Triple K) :
    stretch S a (stretch S b p) = stretch S (a*b) p := by
  simp [stretch,mul_assoc]

theorem stretch_shift (a : K) (p q : Triple K) :
    stretch S a (shift S p q) = shift S (stretch S a p) (stretch S a q) := by
  simp only [stretch,shift,map_mul,middle,high,Prod.mk.injEq]
  exact ⟨by ring,by ring,by ring⟩

theorem stretch_u (a : K) (p : Triple K) : u S (stretch S a p) = a * high S a * u S p := by
  simp only [u,stretch,middle,high,map_mul,S.twice]
  ring

theorem stretch_v (a : K) (p : Triple K) :
    v S (stretch S a p) = middle S a * high S a * v S p := by
  simp only [v,stretch,middle,high,map_mul,map_pow,S.twice]
  ring

theorem stretch_norm (a : K) (p : Triple K) :
    norm S (stretch S a p) = high S a^2 * norm S p := by
  simp only [norm,stretch_u,stretch_v]
  simp only [stretch,middle,high]
  ring

end QIso.Supplement.Ree
