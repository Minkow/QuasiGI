import Supplement.RankTwo.Range
import Supplement.PolarPair.Axes

/-!
# Parameters at a singular line

On a normalized hyperbolic pair, the polar equation asks for a
fixed point of the shape involution. The quadratic marking, if
present, imposes the additional equation that the parameter vanish.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Recognition
open Module Submodule Polar Isometry
universe u v w
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]

def Admissible (O : Model K V) (a : K) := a = O.s.star a ∧ (O.marked = true → a = 0)
abbrev Parameters (O : Model K V) := {a : K // Admissible O a}
def width (O : Model K V) := Nat.card (Parameters O)

theorem zero_admissible (O : Model K V) : Admissible O 0 := ⟨(map_zero _).symm,fun _ => rfl⟩

theorem width_pos [Finite K] (O : Model K V) : 0 < width O := by
  letI : Nonempty (Parameters O) := ⟨⟨0,zero_admissible O⟩⟩
  exact Nat.card_pos

variable {O : Model K V} {x y : V}

theorem admissible_step (s : Singular O x) (h : O.B y x = 1) (a : K) :
    (O.B (y+a•x) (y+a•x) = O.B y y ∧ O.q (y+a•x) = O.q y) ↔ Admissible O a := by
  have b : O.B (y+a•x) (y+a•x) = O.B y y + (a - O.s.star a) := by
    rw [O.B.add_left,O.B.add,O.B.add,O.B.scale,O.B.scale,O.B.scale_left a x x,
      s.1,mul_zero,mul_zero,add_zero,O.swap y (a•x),O.B.scale,h,mul_one,sub_eq_add_neg,add_assoc]
  have q (m : O.marked = true) : O.q (y+a•x) = O.q y + a := by
    rw [(O.extra m).2.2,(s.scale _).2,O.B.scale,h,mul_one,add_zero]
  rw [Admissible,b,add_eq_left,sub_eq_zero]
  refine and_congr_right fun _ => ⟨fun k m => add_eq_left.mp ((q m).symm.trans k),fun k => ?_⟩
  cases m : O.marked with
  | true => rw [q m,k m,add_zero]
  | false => rw [(O.plain m).1]; rfl

theorem admissible_iff (s : Singular O x) (t : Singular O y) (h : O.B y x = 1) (a : K) :
    Singular O (y+a•x) ↔ Admissible O a := by
  simpa only [Singular,t.1,t.2] using admissible_step s h a

theorem pair_nz (P : Pair O) : P.u ≠ 0 ∧ P.v ≠ 0 :=
  ⟨fun e => one_ne_zero (P.vu.symm.trans (by rw [e]; simp)),
    fun e => one_ne_zero (P.vu.symm.trans (by rw [e]; simp))⟩

end QIso.Supplement.Recognition

namespace QIso.Supplement.RankOne
universe v
open Module Polar Isometry PolarPair LowPolar Recognition Hyperbolic
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {a d : K}

theorem partner_parameter (P : Pair O) (s : SplitCase O) :
    ∃ c, c ≠ 0 ∧ Recognition.Admissible O c := by
  rcases s with ⟨c,h⟩|t
  · have n : ¬ O.s.Skew := fun l => h (l.identity c)
    unfold Parabolic.Shape.Skew at n
    push_neg at n
    obtain ⟨a,p⟩ := n
    exact ⟨_,p,by rw [map_add,O.s.star_star,add_comm],
      fun m => (h ((O.extra m).1.identity c)).elim⟩
  have u := O.vanishes (t (P.v + (1 : K) • P.u))
  exact ⟨_,one_ne_zero,(admissible_iff (O := O) ⟨P.uu,P.qu⟩ ⟨P.vv,P.qv⟩ P.vu 1).mp u⟩

theorem to_long (k : Recognition.Admissible O a) : PolarPair.Admits O (O.s.σ a) := by
  refine ⟨?_,fun m => by rw [k.2 m,map_zero]⟩
  rw [O.s.invol,mul_comm]
  exact k.1

theorem direction (P : Pair O) (s : SplitCase O) :
    ∃ d, d ≠ 0 ∧ PolarPair.Admits O d := by
  obtain ⟨a,n,k⟩ := partner_parameter P s
  exact ⟨_,(map_ne_zero O.s.σ).mpr n,to_long k⟩

theorem times (m : PolarPair.Admits O d) (f : O.s.σ a = a) :
    PolarPair.Admits O (d*a) := by
  refine ⟨by rw [map_mul,m.equation,f,mul_right_comm],fun h => ?_⟩
  rw [m.marked h,zero_mul]

theorem ratio {t : K} (m : PolarPair.Admits O d) (k : PolarPair.Admits O t) :
    O.s.σ (t/d) = t/d := by
  rw [map_div₀,m.equation,k.equation,mul_div_mul_right _ _ (eta_ne O)]

end QIso.Supplement.RankOne
