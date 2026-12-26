import Supplement.FixedPair.Block
import Supplement.SmallRank.Scale

/-!
# Moving a diagonal between hyperbolic pairs

The exchange and the auxiliary translation will be used in the
same argument. The two endpoints only have to match up to
nonzero scalars.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.FixedPair
open LowPolar Hyperbolic Parabolic
universe v
variable {K : Type v} [Field K] {s : Shape K} {a z : K}

open Isometry LowPolar PolarPair SmallRank
open _root_.Matrix (SpecialLinearGroup)
open Polar hiding step
variable {V : Type v} [AddCommGroup V] [Module K V] {O : Model K V}
  {n : ℕ} {C : Chart O n} {i j : Fin n} {t : Kˣ}
  {H : Subgroup (V ≃ₗ[K] V)} {g : V ≃ₗ[K] V}

theorem transport (P Q : Pair O) (h : g ∈ fullGroup O) {x y : K}
    (l : g P.u = x • Q.u) (r : g P.v = y • Q.v) (u : x ≠ 0) (v : y ≠ 0)
    (t : Kˣ) : g * axis P t = axis Q t * g := by
  ext w
  obtain ⟨⟨b,z⟩,rfl⟩ := P.part.split.surjective w
  have ortho (a c : V) (m : K) (d : m ≠ 0) (e : g a = m • c) (k : O.B a z.val = 0) :
      O.B c (g z.val) = 0 := by
    have f := (h.1 a z.val).trans k
    rw [e,O.B.scale_left] at f
    exact (mul_eq_zero.mp f).resolve_left ((map_ne_zero _).mpr d)
  have p : O.B Q.u (g z.val) = 0 := by
    apply ortho _ _ _ u l
    have k := (P.part.orth _).mp z.property (1,0)
    change O.B ((1 : K) • P.u + (0 : K) • P.v) z.val = 0 at k
    rwa [one_smul,zero_smul,add_zero] at k
  have q : O.B Q.v (g z.val) = 0 := by
    apply ortho _ _ _ v r
    have k := (P.part.orth _).mp z.property (0,1)
    change O.B ((0 : K) • P.u + (1 : K) • P.v) z.val = 0 at k
    rwa [one_smul,zero_smul,zero_add] at k
  rw [LinearEquiv.mul_apply,LinearEquiv.mul_apply,action,P.part.apply,P.part.apply]
  change g (((t : K)*b.1) • P.u + (((t⁻¹ : Kˣ) : K)*b.2) • P.v + z.val) =
    axis Q t (g (b.1 • P.u + b.2 • P.v + z.val))
  simp only [map_add,map_smul,l,r,LowPolar.first,LowPolar.second,axis_perp Q t _ p q,smul_smul]
  congr 3 <;> ring

def D (C : Chart O n) (i : Fin n) := axis (planePair C i)

def X (C : Chart O n) (e : i ≠ j) (a : K) := linear C (BlockTest.move K e a)

theorem same_line (p : g ∈ fullGroup O) (u : g (E C i) = E C i)
    (v : g (F C i) = F C i) (t : Kˣ) : Commute (D C i t) g :=
  (transport (planePair C i) (planePair C i) p
    (u.trans (one_smul K _).symm) (v.trans (one_smul K _).symm) one_ne_zero one_ne_zero t).symm

theorem signed {σ : Equiv.Perm (Fin n)} {A : SpecialLinearGroup (Fin n) K}
    {f : Fin n → Kˣ} (b : SL.Signed A σ f) (i : Fin n) (t : Kˣ) :
    linear C A * D C i t = D C (σ i) t * linear C A := by
  obtain ⟨_,nx,m⟩ := scaled_E C b i
  obtain ⟨_,ny,z⟩ := scaled_F C b i
  exact transport (planePair C i) (planePair C (σ i)) (linear_iso C _) m z nx ny t

end QIso.Supplement.FixedPair
