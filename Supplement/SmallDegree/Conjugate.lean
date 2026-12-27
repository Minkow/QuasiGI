import Supplement.SmallDegree.Central
import Supplement.SmallDegree.Directions

/-!
# A conjugate for every residual direction

Choose a parameter z so that multiplication by the detected slide
cancels its nonzero scalar through the cross term. A transvection
on the chosen direction realizes this product by conjugation.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.SmallDegree
open Module Submodule Recognition Isometry PolarPair
open Polar hiding step
universe v w u
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V}
open FullDegree Hyperbolic Index

variable (P : Pair O)
local notation "R" => P.part.rest
variable [Finite V] [Finite K]

omit [Finite K] [Finite V] in
theorem crossing {u : R} (n : u ≠ 0) {t : K} (a : t ≠ 0) :
    ∃ z : R, twist O * O.B z.val u.val = -t ∧ O.B u.val z.val ≠ 0 := by
  obtain ⟨y,r⟩ := P.residual.unit n
  let z := O.B.σ.symm (O.s.η * -t) • y
  have e : twist O * O.B z.val u.val = -t := by
    change twist O * P.residual.B (O.B.σ.symm (O.s.η * -t) • y) u = _
    rw [P.residual.B.scale_left,r,mul_one]
    change twist O * O.B.σ _ = _
    rw [O.B.σ.apply_symm_apply,←mul_assoc,PolarPair.cancel,one_mul]
  exact ⟨z,e,fun m => neg_ne_zero.mpr a (e.symm.trans (by rw [O.B.flip_zero m,mul_zero]))⟩

variable {X : Type w} [MulAction (Recognition.Derived O) X] {Z : Type u} [CommGroup Z]

theorem new_label (hi : 5 ≤ finrank K V) (h : Flat O) (q : 2 < Nat.card K)
    (χ : Support (group P) X Z) (b : ¬ Constant P χ.val) (u : R) (n : u ≠ 0) :
    ∃ ψ : Support (group P) X Z, ψ.val ≠ χ.val ∧ OnPerp P χ.val ψ.val u := by
  obtain ⟨f,t,a,r,k⟩ := detected P hi h q χ.val b u
  obtain ⟨z,c,p⟩ := crossing P n a
  obtain ⟨j,m,l⟩ := Simplicity.long (.inl hi) (h u.val) (all_admit P h (O.B u.val z.val)⁻¹)
  let g : Recognition.Derived O := ⟨j,m⟩
  have i : g.val P.u = P.u := by
    change j P.u = _
    rw [l,O.B.flip_zero (left P u),mul_zero,zero_smul,add_zero]
  have v : g.val P.v = P.v := by
    change j P.v = _
    rw [l,O.B.flip_zero (right P u),mul_zero,zero_smul,add_zero]
  have norm (y : Recognition.Derived O) (hy : y ∈ group P) : g*y*g⁻¹ ∈ group P := by
    obtain ⟨w,s⟩ := data P ⟨y,hy⟩
    exact ⟨_,FullDegree.conjugate P i v s⟩
  obtain ⟨ψ,e⟩ := Index.pull (H := group P) g norm χ
  refine ⟨ψ,?_,?_⟩
  · obtain ⟨y,d,s⟩ := exists_param P hi z
    have prod := s.mul r (h P.u) (left P z) (left P u)
    rw [c,add_neg_cancel_right] at prod
    have conj := s.conj (inside O g.property)
    have w : g.val z.val = z.val + u.val := by
      change j z.val = _
      rw [l,inv_mul_cancel₀ p,one_smul]
    rw [i,w] at conj
    have t := e y (y*f) (Subtype.ext (LinearEquiv.ext fun x => (conj x).trans (prod x).symm))
    intro d
    rw [d,map_mul] at t
    exact k (mul_left_cancel (t.symm.trans (mul_one _).symm))
  intro y s
  obtain ⟨d,r⟩ := spec P y
  have w : g.val (param P y).val = (param P y).val := by
    change j _ = _
    rw [l,s,mul_zero,zero_smul,add_zero]
  have conj := r.conj (inside O g.property)
  rw [i,w] at conj
  exact e y y (Subtype.ext (LinearEquiv.ext fun x => (conj x).trans (r x).symm))

end QIso.Supplement.SmallDegree
