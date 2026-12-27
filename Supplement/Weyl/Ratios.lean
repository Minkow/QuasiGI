import Supplement.Weyl.Reflection
import Supplement.Chamber.Semilinear

/-!
# Reading square multipliers from the two root groups

Only setwise preservation of the two roots is assumed. The same
negative parameter occurs for all nonzero choices of t.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise MatrixGroups
namespace QIso.Supplement.Hexagon
open Subgroup MulAction
universe v
variable {K G : Type v} [Field K] [Group G]

namespace Axis
variable (R : Axis K G)

variable {f : MulAut G} {g : K → K}

theorem target (m : f • R.negRoot = R.negRoot) (a : K) :
    ∃ v, f (R.Y a) = R.Y v := by
  have u := (aut_mem (a := f)).mpr (R.Y_mem a)
  rw [m] at u
  obtain ⟨v,k⟩ := u
  exact ⟨v,k.symm⟩

theorem reflected {t s v a : K} (e : ∀ x, f (R.X x) = R.X (g x))
    (n : t ≠ 0) (w : f (R.Y (-t⁻¹)) = R.Y s) (y : f (R.Y (-a)) = R.Y v) :
    R.word (g t) s * R.X (g (t^2*a)) = R.Y v * R.word (g t) s := by
  have z := congrArg f (R.exchange n a)
  unfold word at *
  simp only [map_mul,e,w,y] at z
  exact z

theorem values (j : Function.Injective g) (e : ∀ x, f (R.X x) = R.X (g x))
    (m : f • R.negRoot = R.negRoot) (a : K) :
    ∃ v, ∀ t : K, g (t^2*a) = -((g t)^2*v) := by
  obtain ⟨v,y⟩ := R.target m (-a)
  refine ⟨v,fun t => ?_⟩
  have z : g 0 = 0 := R.inj (by rw [←e,R.zero,map_one])
  by_cases n : t = 0
  · simp [n,z]
  obtain ⟨s,w⟩ := R.target m (-t⁻¹)
  obtain ⟨b,r⟩ := R.target m (-1)
  have k : g (t^2*1) ≠ 0 := fun h => (mul_ne_zero (pow_ne_zero _ n) one_ne_zero)
    (j (h.trans z.symm))
  exact R.transfer (R.parameter k (R.reflected e n w r)) (R.reflected e n w y)

theorem square_law (j : Function.Injective g) (e : ∀ x, f (R.X x) = R.X (g x))
    (m : f • R.negRoot = R.negRoot) (a t : K) :
    g (t^2*a) * g 1 = g (t^2) * g a := by
  obtain ⟨x,u⟩ := R.values j e m a
  obtain ⟨y,v⟩ := R.values j e m 1
  simp only [mul_one] at v
  have h := u 1
  have k := v 1
  rw [one_pow,one_mul] at h
  rw [one_pow] at k
  exact (congrArg₂ (· * ·) (u t) k).trans ((show -((g t)^2*x) * -((g 1)^2*y) =
    -((g t)^2*y) * -((g 1)^2*x) by ring).trans (congrArg₂ (· * ·) (v t).symm h.symm))

end Axis
end QIso.Supplement.Hexagon
