import Supplement.Mirror.Axes

/-!
# Transposing and rescaling axes

The quadratic marking is determined by the diagonal of the
polar form in odd characteristic. In characteristic two the
following constructions are used only on unmarked forms.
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

def Determined (O : Model K V) := O.marked = true → (2 : K) ≠ 0

theorem unmarked (u : Hyperbolic.Twisted O.s) : Determined O := by
  obtain ⟨a,n⟩ := u
  exact fun m => (n ((O.extra m).1.identity a)).elim

theorem Determined.agree (p : Determined O) (e : O.B x x = O.B y y) :
    O.q x = O.q y := by
  cases m : O.marked with
  | false => rw [(O.plain m).1]; rfl
  | true =>
    rw [O.self m,O.self m] at e
    exact mul_left_cancel₀ (p m) e

theorem Determined.axis (p : Determined O) (h : O.B.allowed x a) :
    O.marked = true → O.q x = a := by
  intro m
  apply mul_left_cancel₀ (p m)
  rw [←O.self m,h.2,O.twist,O.sign,(O.extra m).1.eta,(O.extra m).1.identity,
    neg_neg,one_mul,two_mul]

theorem scale [Finite V] (p : Determined O) (r : O.B x x ≠ 0)
    (l : a ≠ 1) (k : O.s.σ a * a = 1) :
    ∃ g ∈ fullGroup O, g x = a • x ∧ ∀ z, O.B x z = 0 → g z = z := by
  have b : O.B x x = O.B (a • x) (a • x) := by
    rw [O.B.scale_left,O.B.scale,O.twist,←mul_assoc,k,one_mul]
  have e : O.B (x - a • x) x ≠ 0 := by
    rw [O.B.sub_left,O.B.scale_left,O.twist]
    intro h
    have t : O.s.σ a = 1 := mul_right_cancel₀ r (by rw [one_mul]; exact (sub_eq_zero.mp h).symm)
    exact l (O.s.σ.injective (by rw [t,map_one]))
  obtain ⟨g,i,m,u⟩ := match_line b (p.agree b) e
  exact ⟨g,i,m,fun z y => u z y (by rw [O.B.scale_left,y,mul_zero])⟩

variable {n : ℕ} {z : Fin n → P.part.rest} {i l : Fin n}

theorem Axes.length (p : Axes P.residual.B z a) (i : Fin n) :
    O.B (z i).val (z i).val = a := p.diag i

theorem Axes.zero (p : Axes P.residual.B z a) (e : i ≠ l) :
    O.B (z i).val (z l).val = 0 := p.orth e

theorem Axes.fixed (p : Axes P.residual.B z a) (i : Fin n) :
    O.B.ε * O.B.σ a = a := by rw [←p.length i,←O.B.swap]

theorem Axes.allowed (p : Axes P.residual.B z a) (e : i ≠ l) :
    O.B.allowed (z i - z l).val a := by
  refine ⟨p.nz,?_⟩
  rw [Submodule.coe_sub,O.B.sub_left,O.B.sub_right,O.B.sub_right,p.zero e,p.zero e.symm,
    p.length,p.length,p.fixed i]
  abel

theorem Axes.diff (p : Axes P.residual.B z a) (e : i ≠ l) :
    (z i).val - (O.B (z i - z l).val (z i).val / a) • (z i - z l).val = (z l).val := by
  rw [Submodule.coe_sub,O.B.sub_left,p.zero e.symm,p.length,sub_zero,div_self p.nz,
    one_smul,sub_sub_cancel]

theorem Axes.diff' (p : Axes P.residual.B z a) (e : i ≠ l) :
    (z l).val - (O.B (z i - z l).val (z l).val / a) • (z i - z l).val = (z i).val := by
  rw [Submodule.coe_sub,O.B.sub_left,p.zero e,p.length,zero_sub,neg_div,div_self p.nz,
    neg_smul,one_smul]
  abel

theorem Axes.swap [Finite V] (p : Axes P.residual.B z a) (q : Determined O)
    (e : i ≠ l) :
    ∃ g ∈ fullGroup O, g P.u = P.u ∧ g P.v = P.v ∧
      g (z i).val = (z l).val ∧ g (z l).val = (z i).val ∧
      ∀ k, k ≠ i → k ≠ l → g (z k).val = (z k).val := by
  obtain ⟨g,m,r⟩ := reflect (p.allowed e) (q.axis (p.allowed e))
  exact ⟨g,m,r.fixes (O.B.flip_zero (left _ _)),r.fixes (O.B.flip_zero (right _ _)),
    (r _).trans (p.diff e),(r _).trans (p.diff' e),
    fun k b c => r.fixes (by rw [Submodule.coe_sub,O.B.sub_left,p.zero b.symm,p.zero c.symm,
      sub_zero])⟩

end QIso.Supplement.Mirror
