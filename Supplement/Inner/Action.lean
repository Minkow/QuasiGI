import Supplement.Inner.Inner
import Supplement.FrameSize
import Quasigroup.SocleAut

/-!
# Recording the restriction of conjugation

Work in the kernel of the action on the scalar field. A single
element of the generated algebra determines the induced action on
the subgroup, even if the conjugating element lies outside it.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Matrix.Frame
open Module Subgroup Socle Diagonal Clifford
universe v w
variable {K V F : Type v} [Field K] [AddCommGroup V] [Module K V] [Group F]
  {P : Subgroup (AddAut V)} (A : Frame P K) {f : P →* F} {S : Subgroup F}

variable {N : Subgroup P}

def stabilizes (N : Subgroup P) (g : P) := ∀ t ∈ N, g*t*g⁻¹ ∈ N

def restriction (N : Subgroup P) (g : P) (l : g ∈ A.H) (p : stabilizes N g) :
    End K (A.space N) where
  toFun x := ⟨_,A.move_space g p x.property⟩
  map_add' x y := Subtype.ext (map_add (A.move g) x.val y.val)
  map_smul' k x := by
    apply Subtype.ext
    apply LinearMap.ext
    intro v
    exact A.linear l k (x.val (g.val.symm v))

variable [Finite K] [Finite V] [Nontrivial V]

theorem labels {X : Type w} (n : N ≤ A.H) (s : Simple (A.space N)) (z : Central K (A.space N))
    (b : ℕ) (size : A.width N ≤ b) (g : X → P) (h : ∀ i, g i ∈ A.H)
    (p : ∀ i, stabilizes N (g i)) :
    ∃ c : X → Fin (Nat.card K ^ b), ∀ i j, c i = c j →
      ∀ t ∈ N, g i*t*(g i)⁻¹ = g j*t*(g j)⁻¹ := by
  let a (i : X) := A.restriction N (g i) (h i) (p i)
  have o (i : X) : a i 1 = 1 := Subtype.ext (map_one (A.move (g i)))
  have m (i : X) (x y : A.space N) : a i (x*y) = a i x * a i y :=
    Subtype.ext (map_mul (A.move (g i)) x.val y.val)
  choose u l using fun i => Matrix.inner s z (a i) (o i) (m i)
  letI : FiniteDimensional K (A.space N) := Module.Finite.of_finite
  have k : Nat.card (A.space N) ≤ Nat.card K ^ b :=
    (Module.natCard_eq_pow_finrank (K := K)).trans_le (Nat.pow_le_pow_right Nat.card_pos size)
  let e := Fin.castLE k ∘ Finite.equivFin (A.space N)
  have inj : Function.Injective e := fun _ _ t =>
    (Finite.equivFin (A.space N)).injective (Fin.ext (congrArg (@Fin.val (Nat.card K ^ b)) t))
  refine ⟨fun i => e (u i),fun i j t x hx => ?_⟩
  have same : u i = u j := Units.ext (inj t)
  let r : A.space N := ⟨_,A.belongs (n hx) hx⟩
  have y := l i r
  rw [same,l j] at y
  have w : a j r = a i r := (u j).isUnit.mul_right_inj.mp y
  apply Subtype.ext
  apply AddEquiv.ext
  intro v
  exact DFunLike.congr_fun (congrArg Subtype.val w.symm) v

end QIso.Supplement.Matrix.Frame
