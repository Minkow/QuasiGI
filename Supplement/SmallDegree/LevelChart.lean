import Supplement.SmallDegree.Endpoints

/-!
# A normalized section of any quadratic level

After prescribing a nonzero coordinate, each residual vector gives
one coset of the admissible parameters. This also counts the extra
scalar choices when the field involution is nontrivial.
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

def Same (O : Model K V) (y x : V) : Prop := O.B y y = O.B x x ∧ O.q y = O.q x

theorem Same.smul {x y : V} (h : Same O y x) (c : K) : Same O (c • y) (c • x) := by
  refine ⟨by rw [O.B.scale,O.B.scale,O.B.scale_left,O.B.scale_left,h.1],?_⟩
  cases m : O.marked with
  | true => rw [(O.extra m).2.1,(O.extra m).2.1,h.2]
  | false => rw [(O.plain m).1]; rfl

variable (P : Pair O)

theorem slice_count (x : V) :
    Nat.card {y : V // Same O y x ∧ O.B y P.u = 1} = Nat.card (Rest P) * width O := by
  apply chart_count P (fun y => Same O y x)
  · intro z
    obtain ⟨a,e⟩ := FullDegree.adjust (singular_u P) (chart_unit P (rest_u P z) 0) x
    refine ⟨a,?_⟩
    simpa only [chart,zero_smul,add_zero,add_assoc,Same] using e
  intro z c e a
  have k : chart P z.val (c+a) = chart P z.val c + a • P.u := by
    rw [chart,chart,add_smul,add_assoc,add_assoc]
  rw [k,Same,←e.1,←e.2]
  exact admissible_step (singular_u P) (chart_unit P (rest_u P z) _) a

def coordinate (x : V) (y : Shell O x) : K := O.B.σ.symm (O.B y.val P.u)

theorem slice_nz [Finite V] [Finite K] (x : V) {c : K} (n : c ≠ 0) :
    Nat.card {y // coordinate P x y = c} =
      Nat.card K ^ (finrank K V - 2) * width O := by
  let A := {y : V // Same O y (c⁻¹ • x) ∧ O.B y P.u = 1}
  let f (y : A) : {y // coordinate P x y = c} :=
    ⟨⟨c • y.val,by
      have h := y.property.1.smul c
      rw [smul_inv_smul₀ n] at h
      exact h⟩,O.B.σ.symm_apply_eq.mpr (by rw [O.B.scale_left,y.property.2,mul_one])⟩
  have i : Function.Injective f := fun y z h => Subtype.ext (smul_right_injective _ n
    (congrArg (fun u : {y // coordinate P x y = c} => u.val.val) h))
  have s : Function.Surjective f := by
    rintro ⟨⟨y,h⟩,t⟩
    have e : O.B y P.u = O.B.σ c := O.B.σ.symm_apply_eq.mp t
    have a : O.B (c⁻¹ • y) P.u = 1 := by
      rw [O.B.scale_left,e,map_inv₀,inv_mul_cancel₀ ((map_ne_zero _).mpr n)]
    exact ⟨⟨_,Same.smul (show Same O y x from h) c⁻¹,a⟩,
      Subtype.ext (Subtype.ext (smul_inv_smul₀ n _))⟩
  rw [←Nat.card_congr (Equiv.ofBijective f ⟨i,s⟩)]
  dsimp only [A]
  rw [slice_count,Module.natCard_eq_pow_finrank (K := K) (V := Rest P),rest_rank]

local notation "R" => P.part.rest

theorem add_null (z : R) (c : K) : Same O (z.val+c•P.u) z.val := by
  have s := (singular_u P).scale c
  have a : O.B z.val (c • P.u) = 0 := by
    rw [O.B.scale,O.B.flip_zero (left P z),mul_zero]
  refine ⟨by rw [O.B.add_left,O.B.add,O.B.add,s.1,a,O.B.flip_zero a,add_zero,add_zero,add_zero],?_⟩
  cases m : O.marked with
  | true => rw [(O.extra m).2.2,s.2,a,add_zero,add_zero]
  | false => rw [(O.plain m).1]; rfl

theorem slice_zero [Finite K] [Finite V] (x : V) (w : R) (e : Same O w.val x) :
    Nat.card {y // coordinate P x y = 0} =
      Nat.card K * Nat.card (Shell P.residual w) := by
  let f (u : K × Shell P.residual w) : {y // coordinate P x y = 0} :=
    ⟨⟨u.2.val.val + u.1 • P.u,
      (add_null P u.2.val u.1).1.trans (u.2.property.1.trans e.1),
      (add_null P u.2.val u.1).2.trans (u.2.property.2.trans e.2)⟩,
      O.B.σ.symm_apply_eq.mpr (by
        rw [O.B.add_left,O.B.flip_zero (left P _),O.B.scale_left,P.uu,
          mul_zero,zero_add,map_zero])⟩
  have i : Function.Injective f := by
    rintro ⟨a,y⟩ ⟨b,z⟩ h
    have t : y.val.val + a • P.u = z.val.val + b • P.u :=
      congrArg (fun v : {y // coordinate P x y = 0} => v.val.val) h
    have r := congrArg (O.B P.v) t
    rw [O.B.add,O.B.add,right,right,O.B.scale,O.B.scale,P.vu,mul_one,mul_one,zero_add,zero_add] at r
    subst b
    exact Prod.ext rfl (Subtype.ext (Subtype.ext (add_right_cancel t)))
  have s : Function.Surjective f := by
    rintro ⟨⟨y,a,b⟩,t⟩
    have k : O.B y P.u = 0 := (O.B.σ.symm_apply_eq.mp t).trans (map_zero _)
    let c := O.B P.v y
    have g : y - c • P.u ∈ R := by
      apply (P.part.orth _).mpr
      intro r
      have l : O.B P.u (y - c • P.u) = 0 := by
        rw [O.B.sub_right,O.B.flip_zero k,O.B.scale,P.uu,mul_zero,sub_zero]
      have m : O.B P.v (y - c • P.u) = 0 := by
        rw [O.B.sub_right,O.B.scale,P.vu,mul_one]
        exact sub_self _
      change O.B (r.1 • P.u + r.2 • P.v) _ = _
      rw [O.B.add_left,O.B.scale_left,O.B.scale_left,l,m,mul_zero,mul_zero,zero_add]
    let z : R := ⟨_,g⟩
    have h : z.val+c•P.u = y := sub_add_cancel _ _
    have r := add_null P z c
    rw [h] at r
    exact ⟨(c,⟨z,r.1.symm.trans (a.trans e.1.symm),r.2.symm.trans (b.trans e.2.symm)⟩),
      Subtype.ext (Subtype.ext h)⟩
  rw [←Nat.card_congr (Equiv.ofBijective f ⟨i,s⟩),Nat.card_prod]

end QIso.Supplement.SmallDegree
