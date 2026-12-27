import Supplement.Mirror.Axes

/-!
# Diagonalization without a normalization of the symmetry factor

Only ratios of nonzero diagonal entries are fixed by the
involution. Split off one line at a time, preserving the common
length on the smaller form.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Mirror
open Module Submodule Isometry PolarPair Recognition
open Polar hiding step
open FullDegree
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {P : Pair O} {x y w u v' : V} {t d c a b : K}
  {H : Subgroup (V ≃ₗ[K] V)} {g h f j : V ≃ₗ[K] V}

open Sesqui Parabolic Hyperbolic
variable {s : Shape K} {B : Form K V}

theorem nonalternating [Nontrivial V] (u : Twisted s) (t : B.σ = s.σ) :
    ∃ x, B x x ≠ 0 := by
  obtain ⟨a,k⟩ := u
  obtain ⟨x,n⟩ := exists_ne (0 : V)
  have p : ∃ y, B x y ≠ 0 := by
    by_contra! r
    exact n (B.reg _ r)
  obtain ⟨y,m⟩ := p
  by_contra! f
  have h := B.skew f x (a • y)
  rw [B.scale_left,t,B.skew f x y,B.scale,mul_neg,neg_inj] at h
  exact k (mul_right_cancel₀ m h)

variable [Finite K]

theorem length [Nontrivial V] (u : Twisted s) (t : B.σ = s.σ) (n : a ≠ 0)
    (e : B.ε * s.σ a = a) : ∃ x, B x x = a := by
  obtain ⟨x,m⟩ := nonalternating u t
  have q := B.swap x x
  rw [t] at q
  have y : B.ε ≠ 0 := fun h => n (by rw [←e,h,zero_mul])
  have r : s.σ (a / B x x) = a / B x x := by
    rw [map_div₀,←mul_div_mul_left _ _ y,e,←q]
  obtain ⟨b,_,h⟩ := norm_onto u (div_ne_zero n m) r
  exact ⟨b • x,by rw [B.scale_left,B.scale,t,←mul_assoc,mul_comm (s.σ b),h,div_mul_cancel₀ _ m]⟩

variable [Finite V]

theorem diagonal (u : Twisted s) (t : B.σ = s.σ) (n : a ≠ 0)
    (e : B.ε * s.σ a = a) (m : ℕ) (d : finrank K V = m) :
    ∃ z : Fin m → V, Axes B z a := by
  induction m generalizing V with
  | zero => exact ⟨Fin.elim0,n,fun i => i.elim0,fun {i} => i.elim0⟩
  | succ m ih =>
    haveI : Nontrivial V := finrank_pos_iff.mp (by omega : 0 < finrank K V)
    obtain ⟨x,p⟩ := length u t n e
    let D := B.linePart t x n p
    have l : finrank K D.rest = m := by
      have b := D.split.finrank_eq
      rw [finrank_prod,finrank_self] at b
      omega
    obtain ⟨z,r⟩ := ih (B := D.reduced) t e l
    have k (w : D.rest) : B x w.val = 0 := by
      have f := (D.orth _).mp w.property 1
      change B ((1 : K) • x) w.val = 0 at f
      rwa [one_smul] at f
    let y : Fin (m+1) → V := Fin.cons x (fun i => (z i).val)
    refine ⟨y,n,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact p
      | succ i =>
        simp only [y,Fin.cons_succ]
        exact r.diag i
    intro i j f
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact (f rfl).elim
      | succ j =>
        simp only [y,Fin.cons_zero,Fin.cons_succ]
        exact k _
    | succ i =>
      cases j using Fin.cases with
      | zero =>
        simp only [y,Fin.cons_zero,Fin.cons_succ]
        exact B.flip_zero (k _)
      | succ j =>
        simp only [y,Fin.cons_succ]
        exact r.orth (show i ≠ j from fun q => f (congrArg Fin.succ q))

theorem unitary (P : Pair O) (u : Twisted O.s) {m : ℕ} (n : 0 < m)
    (d : finrank K P.part.rest = m) : ∃ a, ∃ z : Fin m → P.part.rest, Axes P.residual.B z a := by
  haveI : Nontrivial P.part.rest := finrank_pos_iff.mp (d.symm ▸ n)
  obtain ⟨x,k⟩ := nonalternating (B := P.residual.B) u O.twist
  exact ⟨_,diagonal (B := P.residual.B) u O.twist k
    (by rw [←O.twist]; exact (P.residual.B.swap x x).symm) m d⟩

end QIso.Supplement.Mirror
