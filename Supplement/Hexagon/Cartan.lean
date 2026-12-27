import Supplement.Hexagon.Pinning

/-!
# Simple-root coordinates on the torus

In the split orientation the first simple root is long. In the
cubic orientation it is short. The first cross character is
respectively a cube or an inclusion, and the second is a norm.
In either orientation their composite on the base field is
cubing. The two simple-root characters determine the coroot
coordinates, including in characteristics two and three.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical MatrixGroups
namespace QIso.Supplement.Hexagon
open Subgroup
universe v
variable {K F G : Type v} [Field K] [Field F] [Group G]

variable [Algebra F K]

structure Edge (F K : Type v) [Field F] [Field K] [Algebra F K] where
  cross : Fˣ →* Kˣ
  cube : ∀ b, norm F (cross b) = b^3
  odd : Odd (Module.finrank F K)

namespace Edge

def split (F : Type v) [Field F] : Edge F F where
  cross := powMonoidHom 3
  cube b := by simp [norm,Algebra.norm_self]
  odd := by rw [Module.finrank_self]; exact odd_one

def cubic (h : Module.finrank F K = 3) : Edge F K where
  cross := Units.map (algebraMap F K).toMonoidHom
  cube b := by
    apply Units.ext
    change Algebra.norm F ((algebraMap F K) (b : F)) = _
    rw [Algebra.norm_algebraMap,h,Units.val_pow_eq_pow_val]
  odd := by rw [h]; exact ⟨1,rfl⟩

variable (L : Edge F K)

def weights : Kˣ × Fˣ →* Kˣ × Fˣ where
  toFun a := (a.1^2 / L.cross a.2, a.2^2 / norm F a.1)
  map_one' := by simp
  map_mul' a b := by
    simp only [Prod.fst_mul,Prod.snd_mul,mul_pow,map_mul,div_mul_div_comm,Prod.mk_mul_mk]

include L in
theorem norm_sign : norm F (-1 : Kˣ) = -1 := by
  apply Units.ext
  change Algebra.norm F (-1 : K) = (-1 : F)
  have e : algebraMap F K (-1) = -1 := by simp
  rw [←e,Algebra.norm_algebraMap,L.odd.neg_one_pow]

theorem kernel {x : Kˣ} {y : Fˣ} (e : L.weights (x,y) = 1) : (x,y) = 1 := by
  have h : x^2 = L.cross y := div_eq_one.mp (congrArg Prod.fst e)
  have r : y^2 = norm F x := div_eq_one.mp (congrArg Prod.snd e)
  have b : y^4 = y^3 := by
    rw [show 4 = 2*2 from rfl,pow_mul,r,←map_pow,h,L.cube]
  have c : y = 1 := mul_left_cancel (show y^3*y = y^3*1 by rw [←pow_succ,mul_one]; exact b)
  rw [c,map_one] at h
  rw [c,one_pow] at r
  have j : x = 1 := by
    have m : (x : K)^2 = (1 : K)^2 := by rw [←Units.val_pow_eq_pow_val,h]; simp
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp m with z | z
    · exact Units.ext z
    have a : x = -1 := Units.ext z
    rw [a,L.norm_sign] at r
    have w : (1 : F) = -1 := congrArg Units.val r
    rw [a]
    exact Units.ext (by simpa using (congrArg (algebraMap F K) w).symm)
  rw [j,c]
  rfl

theorem inj : Function.Injective L.weights := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply eq_bot_iff.mpr
  rintro ⟨x,y⟩ e
  exact mem_bot.mpr (L.kernel (MonoidHom.mem_ker.mp e))

def coordinates [Finite K] [Finite F] : Kˣ × Fˣ ≃* Kˣ × Fˣ :=
  MulEquiv.ofBijective L.weights ⟨L.inj,Finite.surjective_of_injective L.inj⟩

end Edge

end QIso.Supplement.Hexagon
