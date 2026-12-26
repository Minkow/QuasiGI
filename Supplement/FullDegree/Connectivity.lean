import Supplement.FullDegree.Values
import Supplement.Recognition.ExtensionOrbit

/-!
# Connecting two nonzero vectors at a fixed level

Two pivots are enough if the target is perpendicular to the first
pivot. Otherwise insert an intermediate vector with a prescribed
nonzero pairing against each endpoint.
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

variable [Finite K] [Finite V]

theorem sees (O : Model K V) (hi : 3 ≤ finrank K V) {x : V} (n : x ≠ 0) :
    ∃ u, Singular O u ∧ O.B u x = 1 := by
  have out : x ∉ (⊥ : Submodule K V) := by rwa [mem_bot]
  obtain ⟨r,_,t,_⟩ := common_partner O out out
  obtain ⟨u,s,_,p⟩ := Simplicity.seeing O ⊥ (spare O ⊥ (by rw [finrank_bot]; omega))
    (O.B.right r) (fun w h => by rw [mem_bot] at h; rw [h,map_zero]) (y := x) t
  exact ⟨u,s,p⟩

theorem align (O : Model K V) (hi : 3 ≤ finrank K V) {x : V} (n : x ≠ 0) :
    ∃ P : Pair O, O.B x P.u = 1 := by
  obtain ⟨v,s,l⟩ := sees O hi n
  have k : O.B x v ≠ 0 := fun e => one_ne_zero (l.symm.trans (O.B.flip_zero e))
  let u := (O.B x v)⁻¹ • v
  have p : O.B x u = 1 := by rw [O.B.scale]; exact inv_mul_cancel₀ k
  have r : Singular O u := s.scale _
  obtain ⟨c,t,j,b⟩ := O.adjust r.1 r.2 p
  exact ⟨⟨_,_,r.1,j,t,r.2,b⟩,p⟩

theorem connected (hi : Wide O)
    (L : V → V → Prop) (trans : ∀ {a b c}, L a b → L b c → L a c)
    (step : ∀ {v a b}, Singular O v → O.B v a = 1 → O.B v b = 1 →
      O.B b b = O.B a a → O.q b = O.q a → L a b)
    {x y : V} (n : x ≠ 0) (k : y ≠ 0) (f : O.B y y = O.B x x) (q : O.q y = O.q x) :
    L x y := by
  have move {u a b : V} (s : Singular O u) (p : O.B u a ≠ 0) (h : O.B u b = O.B u a)
      (e : O.B b b = O.B a a) (d : O.q b = O.q a) : L a b := by
    let c := O.B.σ.symm (O.B u a)⁻¹
    have t : O.B (c • u) a = 1 := by
      rw [O.B.scale_left,show O.B.σ c = _ from O.B.σ.apply_symm_apply _,inv_mul_cancel₀ p]
    exact step (s.scale c) t (by rw [←t,O.B.scale_left,O.B.scale_left,h]) e d
  have out {z : V} (i : z ≠ 0) : z ∉ (⊥ : Submodule K V) := by rwa [mem_bot]
  obtain ⟨u,s,p⟩ := sees O hi.dim n
  have z : u ≠ 0 := fun e => one_ne_zero (p.symm.trans (by rw [e,O.B.zero_left]))
  obtain ⟨v,_,a,b⟩ := common_partner O (out z) (out k)
  obtain ⟨c,h,j,l⟩ := O.adjust s.1 s.2 a
  let P : Pair O := ⟨u,v+c•u,s.1,j,h,s.2,l⟩
  have link {w : V} (i : O.B P.v w ≠ 0) (e : O.B w w = O.B x x) (d : O.q w = O.q x) :
      L x w := by
    obtain ⟨m,t,r,o,u⟩ := simultaneous P hi x 1 (O.B P.v w)
    exact trans (step s p t o u)
      (move (show Singular O P.v from ⟨P.vv,P.qv⟩) (r.trans_ne i) r.symm
        (e.trans o.symm) (d.trans u.symm))
  by_cases i : O.B u y = 0
  · refine link ?_ f q
    change O.B (v+c•u) y ≠ 0
    rwa [O.B.add_left,O.B.scale_left,i,mul_zero,add_zero]
  obtain ⟨w,t,r,o,m⟩ := simultaneous P hi x (O.B u y) 1
  exact trans (link (r.trans_ne one_ne_zero) o m)
    (move s (t.trans_ne i) t.symm (f.trans o.symm) (q.trans m.symm))

end QIso.Supplement.FullDegree
