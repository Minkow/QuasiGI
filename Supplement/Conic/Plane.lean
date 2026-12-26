import Supplement.Conic.Cover

/-!
# A quadratic extension for the nonsplit four-space

The equation of the anisotropic plane ensures that the
quadratic algebra is a field, including in characteristic two.
Its order is at least four, as required for perfection.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Conic
open Module Submodule Subgroup Polar Isometry PolarPair
open Recognition SmallRank Hyperbolic
open _root_.Matrix (SpecialLinearGroup)
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {P : Pair O}
  {F : Type v} [Field F] [Algebra K F]
variable {T : Type v} [Group T] [IsSimpleGroup T] [Finite K] [Finite V]

open NormCircle

theorem plane (P : Pair O) (dim : finrank K V = 4) (h : ∀ x, O.s.σ x = x)
    (a : ∀ z, P.residual.N z = 0 → z = 0) (e : T ≃* Projectivization (fullGroup O)) :
    SLImage T := by
  obtain ⟨c,d,m,i,s,r⟩ := NormCircle.basis (O := P.residual) (by have := P.rank; omega) h a
  let L := Extension c d
  letI := Fintype.ofFinite K
  letI : Fintype L := Fintype.ofEquiv (K × K) (components c d).symm.toEquiv
  letI : IsDomain L := domain s
  letI : Field L := Fintype.fieldOfDomain L
  have q : 3 < Nat.card L := by
    rw [Nat.card_congr (components c d).toEquiv,Nat.card_prod]
    have j : 2 ≤ Nat.card K := Finite.one_lt_card
    exact (by decide : 3 < 2*2).trans_le (Nat.mul_le_mul j j)
  have n : O.N (i 1).val ≠ 0 := fun k => one_ne_zero (i.map_eq_zero_iff.mp (a _ k))
  have u : m ≠ 0 := by
    intro b
    exact n ((r 1).trans (by rw [b,zero_mul]))
  obtain ⟨t,v,p⟩ := BinaryForm.polarization h n
  let D : Data P L := {
    fixed := h
    i := i
    bar := NormCircle.bar c d
    invol := bar_bar
    unit := by
      change (⟨1+c*0,-(0 : K)⟩ : Extension c d) = ⟨1,0⟩
      rw [mul_zero,add_zero,neg_zero]
    product := bar_mul
    n := NormCircle.norm c d
    origin := by change 0*0+c*0*0+d*0*0 = 0; ring
    norm := NormCircle.product
    m := m
    mn := u
    form := r
    τ := t
    tn := v
    polar := p }
  exact D.cover (by omega) (Or.inl q) e

theorem nonsplit (C : Chart O 1) (dim : finrank K V = 4) (b : PolarPair.Anisotropic C)
    (h : ∀ x, O.s.σ x = x) (e : T ≃* Projectivization (fullGroup O)) : SLImage T := by
  obtain ⟨i,k⟩ := identify C
  apply plane (planePair C 0) dim h _ e
  intro z
  obtain ⟨a,rfl⟩ := i.surjective z
  intro t
  change O.N (i a).val = 0 at t
  rw [k] at t
  exact i.map_eq_zero_iff.mpr (b.off_tail _ (O.vanishes t))

end QIso.Supplement.Conic
