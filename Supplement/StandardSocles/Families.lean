import Supplement.StandardSocles.Points

/-!
# The simple groups in the classical rows

SL and SU use determinant one. The prime on PSp is applied
after taking the projective image. Both forms of orthogonal
notation (the derived group and its projective image) are allowed.
The quadratic form, rather than just its polar form, is preserved.
We also accept the odd-dimensional characteristic-two presentation.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.StandardSocles
open Sesqui Diagonal Subgroup SimpleOrders
universe u

/-- These are presentations of a given group, with no simplicity
claim about the parameter values used in a presentation. -/
inductive Row (T K V : Type u) [Group T] [Field K] [AddCommGroup V] [Module K V] : Prop
  | linear (e : T ≃* Image (special (⊤ : Subgroup (V ≃ₗ[K] V)))) : Row T K V
  | unitary (B : Form K V) (nonid : ∃ c, B.σ c ≠ c) (inv : ∀ c, B.σ (B.σ c) = c)
      (herm : B.ε = 1) (e : T ≃* Image (special B.iso)) : Row T K V
  | symplectic (B : Form K V) (id : ∀ c, B.σ c = c) (alt : B.Alternating)
      (e : T ≃* Image B.iso) : Row T K V
  | symplecticPrime (B : Form K V) (id : ∀ c, B.σ c = c) (alt : B.Alternating)
      (e : T ≃* ↥(_root_.commutator (Image B.iso))) : Row T K V
  | omega (B : Form K V) (q : V → K) (data : QuadraticData B q)
      (e : T ≃* Derived (quadraticGroup K q)) : Row T K V
  | projectiveOmega (B : Form K V) (q : V → K) (data : QuadraticData B q)
      (e : T ≃* Image ⁅quadraticGroup K q,quadraticGroup K q⁆) : Row T K V
  | odd (O : OddForm K V) (e : T ≃* Derived (quadraticGroup K O.q)) : Row T K V
  | projectiveOdd (O : OddForm K V)
      (e : T ≃* Image ⁅quadraticGroup K O.q,quadraticGroup K O.q⁆) : Row T K V

def Standard (T : Type u) [Group T] : Prop :=
  ∃ (K V : Type u) (_ : Field K) (_ : Finite K) (_ : AddCommGroup V)
    (_ : Module K V) (_ : Finite V), Row T K V

variable {T K V : Type u} [Group T] [IsSimpleGroup T] [Field K]
  [AddCommGroup V] [Module K V] [Finite K] [Finite V]
  {H S : Subgroup (V ≃ₗ[K] V)}

theorem of_projective (na : Nonabelian T) (m : MatrixModel H)
    (lower : ⁅H,H⁆ ≤ S) (upper : S ≤ H) (e : T ≃* Image S) :
    MatrixSource T :=
  of_quotient na m lower upper (image_quotient na e).some

theorem of_raw (na : Nonabelian T) (m : MatrixModel H) (e : T ≃* Derived H) :
    MatrixSource T := by
  apply of_interval na m le_rfl (commutator_le_self H) e.symm.toMonoidHom e.symm.surjective
  intro z hz
  have h : e.symm z = 1 := MonoidHom.mem_ker.mp hz
  rw [e.symm.injective (h.trans (map_one e.symm).symm)]
  exact one_mem _

theorem Row.source (na : Nonabelian T) (row : Row T K V) : MatrixSource T := by
  cases row with
  | linear e => exact of_projective na (.inl .linear) (derived_special _) inf_le_left e
  | unitary B a b c e =>
    exact of_projective na (.inl (.unitary B a b c)) (derived_special _) inf_le_left e
  | symplectic B a b e =>
    exact of_projective na (.inl (.symplectic B a b)) (commutator_le_self _) le_rfl e
  | symplecticPrime B a b e =>
    exact of_quotient na (.inl (.symplectic B a b)) le_rfl (commutator_le_self _)
      (derived_quotient na e).some
  | omega B q d e => exact of_raw na (.inl (.orthogonal B q d)) e
  | projectiveOmega B q d e =>
    exact of_projective na (.inl (.orthogonal B q d)) le_rfl (commutator_le_self _) e
  | odd O e => exact of_raw na (.inr ⟨O,rfl⟩) e
  | projectiveOdd O e =>
    exact of_projective na (.inr ⟨O,rfl⟩) le_rfl (commutator_le_self _) e

theorem Standard.source (na : Nonabelian T) (h : Standard T) : MatrixSource T := by
  obtain ⟨K,V,_,_,_,_,_,j⟩ := h
  exact j.source na

theorem Standard.classical (na : Nonabelian T) (h : Standard T) : ClassicalFrom 0 T :=
  (matrix_iff na).mp (h.source na)

end QIso.Supplement.StandardSocles
