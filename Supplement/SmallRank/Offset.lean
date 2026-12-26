import Supplement.SmallRank.Linear
import Supplement.PolarPair.Detection

/-!
# Separating one pivot with a diagonal

The space of parameters is invariant under the line stabilizer.
On the span of two endpoints and the anisotropic summand the
diagonal acts as a scalar on each endpoint and fixes the summand.
Subtract its action on the fixed space to read one coefficient.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.SmallRank
open Module Submodule Subgroup Polar Isometry PolarPair
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {n : ℕ} {C : Chart O n}
  {T : Type v} [Group T]

open Recognition Trim
variable {i j k : Fin n} {H : Subgroup (V ≃ₗ[K] V)}
  {x w : V} {g : V ≃ₗ[K] V} {a : K}

theorem move_line {s : Singular O x} (u : w ∈ growth H s)
    (m : g ∈ H) (p : g ∈ fullGroup O) (e : g x = a • x) (z : a ≠ 0) :
    g w ∈ growth H s := by
  have d : O.s.σ a ≠ 0 := (map_ne_zero _).mpr z
  constructor
  · have h := (p.1 x w).trans u.1
    rw [e,O.B.scale_left,O.twist] at h
    exact (mul_eq_zero.mp h).resolve_left d
  intro c
  obtain ⟨f,h,t,q⟩ := (u.2 ((O.s.σ a)⁻¹ * c)).conj m p
  rw [map_smul,e] at q
  have b := q.scale
  rw [smul_smul,mul_inv_cancel_left₀ d] at b
  exact ⟨_,h,_,b⟩

def offset (U : Submodule K V) (D : V ≃ₗ[K] V) (O : Model K V) (L R : V) (a : K) :=
  U.comap (D.toLinearMap - LinearMap.id - (O.B.right R).smulRight ((a-1) • L))

theorem separate {U : Submodule K V} {D : V ≃ₗ[K] V} {L R : V}
    (h : a ≠ 1) (l : D L = a • L) (r : ∃ c : K, D R = c • R)
    (o : O.B R L = 1) (s : O.B R R = 0) (m : R ∈ U) :
    L ∈ offset U D O L R a ∧ R ∈ offset U D O L R a ∧
    (∀ v, D v = v → O.B R v = 0 → v ∈ offset U D O L R a) ∧
    ∀ v ∈ offset U D O L R a, v ∈ U → D v ∈ U → O.B R v ≠ 0 → L ∈ U := by
  have defn (v : V) : v ∈ offset U D O L R a ↔
      D v - v - O.B R v • ((a-1) • L) ∈ U := Iff.rfl
  refine ⟨?_,?_,?_,?_⟩
  · rw [defn,l,o,one_smul,sub_smul,one_smul,sub_self]
    exact U.zero_mem
  · obtain ⟨c,p⟩ := r
    rw [defn,p,s,zero_smul,sub_zero]
    exact U.sub_mem (U.smul_mem _ m) m
  · intro v e f
    rw [defn,e,f,zero_smul,sub_zero,sub_self]
    exact U.zero_mem
  intro v p t u z
  rw [defn,smul_smul] at p
  have y := (U.sub_mem_iff_right (U.sub_mem u t)).mp p
  exact (U.smul_mem_iff (mul_ne_zero z (sub_ne_zero.mpr h))).mp y

end QIso.Supplement.SmallRank
