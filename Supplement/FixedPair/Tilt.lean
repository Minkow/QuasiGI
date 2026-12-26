import Supplement.FixedPair.Conclusion
import Supplement.RankOne.Long

/-!
# Tilting a long root in the second plane

The diagonal on a balanced pair carries the tilted vector to
a multiple of its translate by b times the first basis vector.
Choose the long-root coefficient to eliminate the original vector.
This calculation does not divide by two.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.FixedPair
open LowPolar Hyperbolic Parabolic
universe v
variable {K : Type v} [Field K] {s : Shape K} {a z : K}

open Isometry LowPolar PolarPair SmallRank
open _root_.Matrix (SpecialLinearGroup)
open Polar hiding step
variable {V : Type v} [AddCommGroup V] [Module K V] {O : Model K V}
  {n : ℕ} {C : Chart O n} {i j : Fin n} {t : Kˣ}
  {H : Subgroup (V ≃ₗ[K] V)} {g : V ≃ₗ[K] V}
open Recognition Trim
variable {c b d : K}

theorem inverse_coefficient (u : Recognition.Admissible O c)
    (n : c ≠ 0) (m : a ≠ 0) (p : O.s.σ a = a) :
    PolarPair.Admits O (-(c*a)⁻¹) := by
  refine ⟨?_,fun k => (n (u.2 k)).elim⟩
  have y : O.s.σ (c*a) * O.s.η = c*a := by
    rw [map_mul,p,mul_right_comm,mul_comm _ O.s.η,←show c = O.s.η * O.s.σ c from u.1]
  have z : O.s.σ (c*a) ≠ 0 := (map_ne_zero _).mpr (mul_ne_zero n m)
  rw [map_neg,map_inv₀,neg_mul,neg_inj]
  apply mul_left_cancel₀ z
  rw [mul_inv_cancel₀ z,mul_left_comm,y,inv_mul_cancel₀ (mul_ne_zero n m)]

theorem balance (l : ContainsLinear C H) (ij : i ≠ j) (x : fixedUnits O.s) :
    ∃ h ∈ H, h (E C i) = (x.val : K) • E C i ∧ h (F C i) = (x.val : K)⁻¹ • F C i := by
  let A := SL.diagonalPair ij x.val
  refine ⟨linear C A,l A,?_⟩
  rw [on_E C (SL.weights ij _),on_F C (SL.weights ij _)]
  simp [Steinberg.scalars,unit_fixed]

theorem tilt {u v : V} {h : V ≃ₗ[K] V} (p : O.B v u = 1)
    (s : Singular O u) (w : Singular O (v + c • u))
    (x : a ≠ 0) (y : h u = a • u) (z : h v = a⁻¹ • v)
    (k : c*(a^2-1) = b) (m : b ≠ 0)
    (l : Long O (v + c • u) (-b⁻¹) g) :
    (g*h) (v+c • u) = (a⁻¹*b) • u := by
  have t : h (v+c • u) = a⁻¹ • ((v+c • u)+b • u) := by
    rw [map_add,map_smul,z,y,add_assoc,←add_smul,smul_add,smul_smul,smul_smul]
    congr 2
    rw [←k]
    field_simp
    ring
  have e : O.B (v+c • u) u = 1 := by rw [O.B.add_left,p,O.B.scale_left,s.1,mul_zero,add_zero]
  rw [LinearEquiv.mul_apply,t,map_smul,l,O.B.add,w.1,O.B.scale,e,mul_one,zero_add,
    neg_mul,inv_mul_cancel₀ m,neg_one_smul,add_comm (v+c • u),add_neg_cancel_right,smul_smul]

theorem seed_at [Finite K] {w u : V} {h : V ≃ₗ[K] V}
    (sub : H ≤ fullGroup O) (s : Singular O u) (n : u ≠ 0)
    (k : h ∈ H) (p : h w = b • u) (q : b ≠ 0)
    (m : g ∈ H) (l : Long O w d g) (y : d ≠ 0) :
    ∃ t, Seed O t ∧ HasLong H O u t := by
  have r := l.conj (sub k)
  rw [p] at r
  have a := r.scale
  have x := H.mul_mem (H.mul_mem k m) (H.inv_mem k)
  exact ⟨_,seed_of_nonzero (a.admits s n (sub x))
    (mul_ne_zero (mul_ne_zero y q) ((map_ne_zero _).mpr q)),_,x,a⟩

theorem grows_tilt {u v x : V}
    (s : Singular O x) (m : g ∈ H) (i : g ∈ fullGroup O) (f : g x = x)
    (z : v ∈ growth H s) (l : Long O (v + c • u) d g)
    (p : O.B (v + c • u) v ≠ 0) (r : d ≠ 0) (a : c ≠ 0) :
    u ∈ growth H s := by
  let U := growth H s
  have y := grow_move z m i f
  rw [l] at y
  have b := (U.smul_mem_iff (mul_ne_zero r p)).mp ((U.add_mem_iff_right z).mp y)
  exact (U.smul_mem_iff a).mp ((U.add_mem_iff_right z).mp b)

end QIso.Supplement.FixedPair
