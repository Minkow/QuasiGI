import Supplement.FullDegree.Translations
import Supplement.PolarIndex.Plane
import Quasigroup.HyperbolicNorm

/-!
# Prescribing both coordinates and the norm

In the perpendicular of a hyperbolic plane, two further dimensions
suffice. With a nonidentity involution, one suffices by norm
surjectivity. In the remaining anisotropic case choose two perpendicular
nonzero vectors. They need not be independent. The norm equation
is over the fixed field, also for a marked form in characteristic two.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.FullDegree
open Module Submodule Recognition Isometry PolarPair
open Polar hiding step
universe v w u
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V}

theorem on_level {x y : V} (e : O.N x = O.N y) :
    O.B x x = O.B y y ∧ O.q x = O.q y := by
  cases m : O.marked with
  | true =>
    simp only [Model.N,m,if_true] at e
    exact ⟨by rw [O.self m,O.self m,e],e⟩
  | false =>
    simp only [Model.N,m,Bool.false_eq_true,if_false] at e
    exact ⟨e,by rw [(O.plain m).1]; rfl⟩

theorem norm_diff [Finite K] {x y : V} (p : O.N x ≠ 0) (q : O.N y ≠ 0)
    (u v : V) :
    ∃ a b : K, O.s.σ a = a ∧ O.s.σ b = b ∧
      a*a*O.N x + b*b*O.N y + O.N u = O.N v := by
  let F := O.s.σ.toRingHom.eqLocusField (RingHom.id K)
  let t : F := ⟨O.N y / O.N x,O.ratio y x⟩
  let c : F := ⟨O.N u / O.N x - O.N v / O.N x,by
    change O.s.σ (_ - _) = _
    rw [map_sub,O.ratio,O.ratio]; rfl⟩
  have nt : t ≠ 0 := fun h => div_ne_zero q p (congrArg Subtype.val h)
  obtain ⟨a,b,e⟩ := Polar.squares one_ne_zero nt c
  refine ⟨a,b,a.property,b.property,?_⟩
  rw [mul_one] at e
  have l := congrArg (fun w : F => w.val * O.N x) e
  simp only [Subfield.coe_add,Subfield.coe_mul,Subfield.coe_zero,add_mul,zero_mul] at l
  change a.val*a.val*O.N x + b.val*b.val*(O.N y / O.N x)*O.N x +
    (O.N u / O.N x - O.N v / O.N x) * O.N x = 0 at l
  rw [mul_assoc (b.val*b.val),div_mul_cancel₀ _ p,sub_mul,
    div_mul_cancel₀ _ p,div_mul_cancel₀ _ p] at l
  exact sub_eq_zero.mp (by rwa [add_sub_assoc])

def Wide (O : Model K V) : Prop :=
  4 ≤ finrank K V ∨ 3 ≤ finrank K V ∧ Hyperbolic.Twisted O.s

theorem Wide.dim (h : Wide O) : 3 ≤ finrank K V :=
  h.elim (fun e => by omega) And.left

variable (Q : Pair O)
local notation "R" => Q.part.rest

theorem add_residue [Finite K] [Finite V] (hi : Wide O)
    (r w : V) (m : ∀ z : R, O.B z.val r = 0) :
    ∃ z : R, O.B (z.val+r) (z.val+r) = O.B w w ∧ O.q (z.val+r) = O.q w := by
  by_cases singular : ∃ x : R, x ≠ 0 ∧ Singular Q.residual x
  · obtain ⟨x,n,s⟩ := singular
    obtain ⟨y,l⟩ := Q.residual.unit n
    obtain ⟨a,t,b,q⟩ := Q.residual.adjust s.1 s.2 l
    let v := y+a•x
    let P : Pair O := ⟨x.val,v.val,s.1,b,t,s.2,q⟩
    obtain ⟨c,h,k⟩ := correct_norm O P r (m x) (m v) w
    refine ⟨v+c•x,?_⟩
    change O.B ((P.v+c•P.u)+r) ((P.v+c•P.u)+r) = _ ∧ O.q ((P.v+c•P.u)+r) = _
    rw [add_comm _ r]
    exact ⟨h,k⟩
  have d : 1 ≤ finrank K R := by
    have := hi.dim
    rw [Q.rank] at this
    omega
  letI : FiniteDimensional K R := Module.Finite.of_finite
  letI : Nontrivial R := finrank_pos_iff.mp (by omega : 0 < finrank K R)
  obtain ⟨x,n⟩ := exists_ne (0 : R)
  have t (v : R) (a : v ≠ 0) : O.N v.val ≠ 0 :=
    fun h => singular ⟨v,a,O.vanishes h⟩
  by_cases dim : 4 ≤ finrank K V
  case neg =>
    have tw := (Or.resolve_left hi dim).2
    have f : ∃ z : K, z * O.s.σ z = O.N w / O.N x.val - O.N r / O.N x.val := by
      by_cases h : O.N w / O.N x.val - O.N r / O.N x.val = 0
      · exact ⟨0,by rw [zero_mul,h]⟩
      obtain ⟨z,_,p⟩ := Hyperbolic.norm_onto tw h (by rw [map_sub,O.ratio,O.ratio])
      exact ⟨z,p⟩
    obtain ⟨z,g⟩ := f
    refine ⟨z • x,on_level ?_⟩
    change O.N (z • x.val + r) = _
    rw [O.orthogonal (by rw [O.B.scale_left,m x,mul_zero]),O.homogeneous,
      mul_comm _ z,g,sub_mul,div_mul_cancel₀ _ (t x n),div_mul_cancel₀ _ (t x n),sub_add_cancel]
  have high : 2 ≤ finrank K R := by rw [Q.rank] at dim; omega
  have l : perp Q.residual.B (K ∙ x) ≠ ⊥ := by
    intro e
    have t := codimension Q.residual.B (K ∙ x)
    rw [e,finrank_bot] at t
    have := size_line K x
    omega
  obtain ⟨y,k,b⟩ := (Submodule.ne_bot_iff _).mp l
  have j : O.B x.val y.val = 0 := O.B.flip_zero (k _ (mem_span_singleton_self _))
  obtain ⟨a,c,f,g,e⟩ := norm_diff (t x n) (t y b) r w
  exact ⟨a•x+c•y,on_level ((O.join j (m x) (m y) f g).trans e)⟩

theorem simultaneous [Finite K] [Finite V] (hi : Wide O)
    (x : V) (a b : K) :
    ∃ y, O.B Q.u y = a ∧ O.B Q.v y = b ∧ O.B y y = O.B x x ∧ O.q y = O.q x := by
  let r := b • Q.u + (a / O.B Q.u Q.v) • Q.v
  have h : O.B Q.u Q.v ≠ 0 := fun e => one_ne_zero (Q.vu.symm.trans (O.B.flip_zero e))
  have t (z : R) : O.B z.val r = 0 := by
    dsimp only [r]
    rw [O.B.add,O.B.scale,O.B.scale,O.B.flip_zero (left Q z),O.B.flip_zero (right Q z),
      mul_zero,mul_zero,add_zero]
  obtain ⟨z,l,k⟩ := add_residue Q hi r x t
  refine ⟨_,?_,?_,l,k⟩
  · dsimp only [r]
    rw [O.B.add,left,zero_add,O.B.add,O.B.scale,O.B.scale,Q.uu,mul_zero,zero_add,
      div_mul_cancel₀ _ h]
  dsimp only [r]
  rw [O.B.add,right,zero_add,O.B.add,O.B.scale,O.B.scale,Q.vu,Q.vv,mul_zero,mul_one,add_zero]

end QIso.Supplement.FullDegree
