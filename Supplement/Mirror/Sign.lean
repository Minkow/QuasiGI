import Supplement.Mirror.Motions

/-!
# Exchanging the pivot lines and reversing one residual axis

When two is invertible, the first residual axis absorbs a sign.
In characteristic two the plane exchange is itself a long root.
This uses the unmarked hypothesis on that branch.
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

variable [Finite K] [Finite V]

theorem binary (P : Pair O) (hi : PolarRange O) (q : Determined O) (d : (2 : K) = 0)
    (n : a ≠ 0) (k : O.B.ε * O.B.σ a = a) :
    ∃ j, Across P j ∧ ∀ z : P.part.rest, j z.val = z.val := by
  let y := P.v + a • P.u
  have h : O.B.allowed y a := by
    unfold y
    refine ⟨n,?_⟩
    rw [O.B.add_left,O.B.add,O.B.add,O.B.scale_left,O.B.scale,O.B.scale,O.B.scale_left,
      P.vv,P.uu,P.vu,P.uv,O.twist,O.sign]
    ring
  have f : O.marked = false := by
    cases u : O.marked with
    | false => rfl
    | true => exact (q u d).elim
  have s : Singular O y := by
    refine ⟨?_,by rw [(O.plain f).1]; rfl⟩
    rw [h.2,k,←two_mul,d,zero_mul]
  have y' : y ≠ 0 := by
    intro e
    have p : O.B y P.u = 1 := by
      unfold y
      rw [O.B.add_left,O.B.scale_left,P.vu,P.uu,mul_zero,add_zero]
    rw [e,O.B.zero_left] at p
    exact zero_ne_one p
  have convert {g : V ≃ₗ[K] V} : Moves O y a g ↔ Long O y (-a⁻¹) g := by
    simp only [Moves,Long,neg_mul,neg_smul,←sub_eq_add_neg,div_eq_inv_mul]
  obtain ⟨g,i,l⟩ := reflect h (q.axis h)
  obtain ⟨j,m,w⟩ := Simplicity.long hi s ((convert.mp l).admits s y' i)
  have r := convert.mpr w
  obtain ⟨u,v⟩ := exchange n k r
  refine ⟨j,⟨m,-a⁻¹,-a,neg_ne_zero.mpr (inv_ne_zero n),neg_ne_zero.mpr n,u,v⟩,fun z => ?_⟩
  apply r.fixes
  unfold y
  rw [O.B.add_left,O.B.scale_left,left,right,mul_zero,zero_add]

theorem signed {z : Fin 3 → P.part.rest} (hi : PolarRange O)
    (p : Axes P.residual.B z a) (q : Determined O) :
    ∃ j, Across P j ∧ j (z 0).val = -(z 0).val ∧
      j (z 1).val = (z 1).val ∧ j (z 2).val = (z 2).val := by
  by_cases d : (2 : K) = 0
  · obtain ⟨j,m,u⟩ := binary P hi q d p.nz (p.fixed 0)
    refine ⟨j,m,?_,u _,u _⟩
    rw [u,eq_neg_iff_add_eq_zero,←two_smul K,d,zero_smul]
  have k : O.B.ε * O.B.σ (a/2) = a/2 := by
    rw [map_div₀,map_ofNat,←mul_div_assoc,p.fixed 0]
  letI : NeZero (2 : K) := ⟨d⟩
  have b : O.B.allowed (z 0).val (a/2) :=
    ⟨div_ne_zero p.nz d,by rw [k,p.length,add_halves]⟩
  have r : z 0 ≠ 0 := by
    intro l
    have e := p.length 0
    rw [l,Submodule.coe_zero,O.B.zero_left] at e
    exact p.nz e.symm
  obtain ⟨j,m,l⟩ := opposite hi r b (q.axis b) k
  have f (i) (n : (0 : Fin 3) ≠ i) : j (z i).val = (z i).val :=
    l _ _ (by rw [p.zero n,zero_div,zero_smul,sub_zero])
  refine ⟨j,m,?_,f 1 (by decide),f 2 (by decide)⟩
  have v : a / (a/2) = 2 := by rw [div_div_eq_mul_div,mul_div_cancel_left₀ _ p.nz]
  have t := l (-(z 0)) (z 0) (by rw [Submodule.coe_neg,p.length,v,two_smul]; abel)
  rw [Submodule.coe_neg,map_neg] at t
  exact neg_eq_iff_eq_neg.mp t

end QIso.Supplement.Mirror
